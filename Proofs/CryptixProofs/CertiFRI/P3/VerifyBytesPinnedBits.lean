import CryptixProofs.CertiFRI.P3.BitsDischarge
import CryptixProofs.CertiFRI.P3.KeyChecksPinned
import CryptixProofs.CertiFRI.P3.KeyChecksImported
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiBaseTight
import CryptixProofs.CertiFRI.P3.VerifyBytesImportedFieldBaseTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedWeak
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractBaseTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMultiBaseTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBaseTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedWeakExtract

/-!
# 124-bit soundness and knowledge corollaries for the pinned byte-level verifier

Composes the production `_tight` soundness, knowledge, and simultaneous-extraction theorems of the
pinned byte-level verifier (shipped and weak, binary and EP1, keyed, imported, and without fixed
traces) with the security-level arithmetic theorems of `P3/TightBoundBits.lean` and
`P3/BitsDischarge.lean`, discharging `2 * NT + N ≤ 2 ^ 48` and the `SQ` ratio per preset.

Also includes the `cBound` security-level corollaries (`cBound_bits_123_7`, `cBound_bits_117_4`,
`cBound_bits_111_4`) for the earlier `QueryBound`-only checked theorems, and the `simBound`
security-level corollaries for simultaneous tight extraction (`VerifyBytesPinnedExtractSim`).
-/

namespace Cryptix.CertiFRI.P3.PinnedBits

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire
  GoldilocksExt3 VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed VerifyBytesPinnedMultiKeyed
  VerifyBytesPinnedImported VerifyBytesPinnedExtract VerifyBytesPinnedExtractBase
  VerifyBytesPinnedExtractSim VerifyBytesPinnedWeak KeyChecked KeyChecksProfile
  TranscriptSim TightBound

private theorem pinned_tight_bits_124_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true) (hS : P.bounds.shards ≤ 2 ^ 16)
    (Q W : ℕ) :
    min 1 (tightBound P.bounds.shards (fixedRootQueries starkModel sys T)
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W) ≤
      (((fixedRootQueries starkModel sys T + Q) +
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ 124 :=
  tightBound_bits_124 P.bounds.shards (fixedRootQueries starkModel sys T)
    (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
    (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W hS
    (two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
      (numQueries_lt_of_keyWith_toPinnedSystem hw hks))
    (pinnedSQ_le_two_mul_16 sys P.bounds _ hS)

private theorem pinned_tight_bits_124_imported {P : Profile} {k : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k.wireOk = true) (hks : k.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true) (hS : P.bounds.shards ≤ 2 ^ 16)
    (Q W : ℕ) :
    min 1 (tightBound P.bounds.shards (fixedRootQueries starkModel sys T)
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W) ≤
      (((fixedRootQueries starkModel sys T + Q) +
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ 124 :=
  tightBound_bits_124 P.bounds.shards (fixedRootQueries starkModel sys T)
    (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
    (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W hS
    (two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
      (numQueries_lt_of_toPinnedSystem hw hks))
    (pinnedSQ_le_two_mul_16 sys P.bounds _ hS)

private theorem pinned_tight_bits_124_noFixed {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hks : k.toPinnedSystem = some sys)
    (hS : P.bounds.shards ≤ 2 ^ 16) (Q W : ℕ) :
    min 1 (tightBound P.bounds.shards 0
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W) ≤
      ((Q + ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards + W : ℕ) : ℝ) /
        2 ^ 124 := by
  have h := tightBound_bits_124 P.bounds.shards 0
    (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
    (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W hS
    (two_nt_add_pinnedBatchQueries_le_pow48 (Nat.zero_le _) hS
      (numQueries_lt_of_toPinnedSystem hw hks))
    (pinnedSQ_le_two_mul_16 sys P.bounds 0 hS)
  simpa only [Nat.zero_add] using h

private theorem pinned_tight_bits_123_4_imported {P : Profile}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hT : fixedTraceOk sys T = true) (hS : P.bounds.shards ≤ 2 ^ 24)
    (hqLo : 128 ≤ sys.fri.numQueries) (hqHi : sys.fri.numQueries ≤ 2048) (Q W : ℕ) :
    min 1 (tightBound P.bounds.shards (fixedRootQueries starkModel sys T)
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W) ≤
      (((fixedRootQueries starkModel sys T + Q) +
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ (123.4 : ℝ) :=
  tightBound_bits_123_4 P.bounds.shards (fixedRootQueries starkModel sys T)
    (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
    (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W hS
    (two_nt_add_pinnedBatchQueries_le_pow48_of_q (fixedRootQueries_le_of_fixedTraceOk hT) hS hqHi)
    (pinnedSQ_le_binary_24 sys P.bounds _ hS hqLo)

private theorem pinned_tight_bits_122_5_ep1 {P : Profile}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hT : fixedTraceOk sys T = true) (hS : P.bounds.shards ≤ 2 ^ 24)
    (hqLo : 55 ≤ sys.fri.numQueries) (hqHi : sys.fri.numQueries ≤ 2048) (Q W : ℕ) :
    min 1 (tightBound P.bounds.shards (fixedRootQueries starkModel sys T)
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W) ≤
      (((fixedRootQueries starkModel sys T + Q) +
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ (122.5 : ℝ) :=
  tightBound_bits_122_5 P.bounds.shards (fixedRootQueries starkModel sys T)
    (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
    (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W hS
    (two_nt_add_pinnedBatchQueries_le_pow48_of_q (fixedRootQueries_le_of_fixedTraceOk hT) hS hqHi)
    (pinnedSQ_le_ep1_24 sys P.bounds _ hS hqLo)

/-! ## Binary pinned soundness (124 bits at `S ≤ 2 ^ 16`, 123.4 bits at `S ≤ 2 ^ 24`) -/

/-- **124-bit soundness of `Profile.verifyBytesPinned` (binary, generated key, field balance,
base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_bits_124 {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ := verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight hw hck
    hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_keyed hw hks hT hS Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinned` (binary, generated key, integer balance,
base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_v6_569_keyed_plain_base_bits_124 {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ := verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight hw hck hks
    hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_keyed hw hks hT hS Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinned` (binary, imported key, checked, field
balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_v6_569_imported_plain_field_base_checked_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksPinnedImported .binary vkBytes T false true = true)
    (hS : P.bounds.shards ≤ 2 ^ 16) :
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
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, -⟩ := keyChecksPinnedImported_spec hchk
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_imported hw hks hT hS Q W)⟩

/-- **123.4-bit soundness of `Profile.verifyBytesPinned` (binary, imported key, checked, field
balance, base-field tables)** for `S ≤ 2 ^ 24` and `P.fri.numQueries ≤ 2048`. -/
theorem verifyBytesPinned_soundness_v6_569_imported_plain_field_base_checked_bits_123_4
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksPinnedImported .binary vkBytes T false true = true)
    (hS : P.bounds.shards ≤ 2 ^ 24) (hqHi : P.fri.numQueries ≤ 2048) :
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
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (123.4 : ℝ)) := by
  obtain ⟨k', sys', hdec', hks', -, -, hT, -, hsys⟩ := keyChecksPinnedImported_spec hchk
  obtain ⟨k'', sys'', hdec'', hks'', -, hgate⟩ := keyChecksPinnedImported_gate hchk
  obtain ⟨-, -, hfriEq⟩ := pinnedGateOk_spec hgate
  obtain ⟨-, hfri, -, -, -, -, -⟩ := pinnedSysOk_spec hsys
  obtain ⟨-, -, hqn, -, -⟩ := Preset.friOk_binary hfri
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked hchk
  have hk1 : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hk2 : k'' = k := Option.some.inj (hdec''.symm.trans hdec)
  subst k''
  have hs1 : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  have hs2 : sys'' = sys := Option.some.inj (hks''.symm.trans hks)
  subst sys''
  have hqLo : 128 ≤ sys.fri.numQueries := hfriEq ▸ hqn
  have hqHi' : sys.fri.numQueries ≤ 2048 := hfriEq ▸ hqHi
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_123_4_imported hT hS hqLo hqHi' Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinned` (binary, imported key, integer balance,
base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_v6_569_imported_plain_base_bits_124 {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesPinned_soundness_v6_569_imported_plain_base_tight hdec hw hck hks hT hroot hma hbl
      hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt hplainC s₀
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_imported hw hks hT hS Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinned` (binary, no fixed traces, field balance,
base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_bits_124 {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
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
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ := verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight hw
    hck hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_noFixed hw hks hS Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinned` (binary, no fixed traces, integer balance,
base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain_base_bits_124 {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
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
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ := verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight hw hck
    hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_noFixed hw hks hS Q W)⟩

/-! ## Weak binary pinned soundness (`verifyBytesPinnedWeak`, 124 bits at `S ≤ 2 ^ 16`) -/

/-- **124-bit soundness of `Profile.verifyBytesPinnedWeak` (binary, generated key, field balance,
base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field_base_bits_124 {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ := verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field_base_tight hw
    hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_keyed hw hks hT hS Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinnedWeak` (binary, no fixed traces, field
balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field_base_bits_124 {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckWeakOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod
                P.bounds (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ := verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field_base_tight
    hw hck hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_noFixed hw hks hS Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinnedWeak` (binary, imported key, checked, field
balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinnedWeak_soundness_v6_569_imported_plain_field_base_checked_bits_124
    {P : Profile} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksPinnedImported .binary vkBytes T false true = true)
    (hS : P.bounds.shards ≤ 2 ^ 16) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toPinnedSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesPinnedWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, -⟩ := keyChecksPinnedImported_spec hchk
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesPinnedWeak_soundness_v6_569_imported_plain_field_base_tight_checked hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_imported hw hks hT hS Q W)⟩

/-! ## EP1 pinned soundness (Balanced & UltraZk: 124 bits at `S ≤ 2 ^ 16`, 122.5 at `S ≤ 2 ^ 24`) -/

/-- **124-bit soundness of `Profile.verifyBytesPinned` (`compact400KBBalanced`, generated key,
field balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base_bits_124 {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base_tight hw hck hks hT hfri hadm
      hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_keyed hw hks hT hS Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinned` (`compact400KBBalanced`, imported key,
field balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_bits_124 {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_tight hdec hw hck hks hT
      hroot hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_imported hw hks hT hS Q W)⟩

/-- **122.5-bit soundness of `Profile.verifyBytesPinned` (`compact400KBBalanced`, imported key,
field balance, base-field tables)** for `S ≤ 2 ^ 24` when `sys.fri = P.fri`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_bits_122_5 {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hS : P.bounds.shards ≤ 2 ^ 24)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hsfri : sys.fri = P.fri)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (122.5 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_tight hdec hw hck hks hT
      hroot hfri hadm hpinOk hmainOk hplainC s₀
  have hq : sys.fri.numQueries = 58 := by rw [hsfri, hfri]; rfl
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_122_5_ep1 hT hS (by omega) (by omega) Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinned` (`compact400KBBalanced`, no fixed traces,
field balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base_bits_124 {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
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
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base_tight
      hw hck hks hnf hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_noFixed hw hks hS Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinned` (`ultraCompact400KBZk`, generated key,
field balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base_bits_124 {P : Profile}
    {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base_tight hw hck hks hT hfri hadm
      hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_keyed hw hks hT hS Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinned` (`ultraCompact400KBZk`, imported key,
field balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_bits_124 {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_tight hdec hw hck hks hT
      hroot hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_imported hw hks hT hS Q W)⟩

/-- **122.5-bit soundness of `Profile.verifyBytesPinned` (`ultraCompact400KBZk`, imported key,
field balance, base-field tables)** for `S ≤ 2 ^ 24` when `sys.fri = P.fri`. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_bits_122_5 {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hS : P.bounds.shards ≤ 2 ^ 24)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hsfri : sys.fri = P.fri)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ (122.5 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_tight hdec hw hck hks hT
      hroot hfri hadm hpinOk hmainOk hplainC s₀
  have hq : sys.fri.numQueries = 55 := by rw [hsfri, hfri]; rfl
  exact ⟨h1, h2, h3, h4, verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_122_5_ep1 hT hS (by omega) (by omega) Q W)⟩

/-- **124-bit soundness of `Profile.verifyBytesPinned` (`ultraCompact400KBZk`, no fixed traces,
field balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base_bits_124 {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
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
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base_tight
      hw hck hks hnf hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_noFixed hw hks hS Q W)⟩

/-! ## Pinned knowledge soundness (124 bits at `S ≤ 2 ^ 16`) -/

/-- **124-bit knowledge soundness of `Profile.verifyBytesPinned` (binary, generated key, field
balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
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
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_tight hw hck hks
      hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_keyed hw hks hT hS Q W)⟩

/-- **124-bit knowledge soundness of `Profile.verifyBytesPinned` (binary, generated key, integer
balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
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
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base_tight hw hck hks hT hma hbl
      hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_keyed hw hks hT hS Q W)⟩

/-- **124-bit knowledge soundness of `Profile.verifyBytesPinned` (`compact400KBBalanced`,
generated key, field balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (77 / 256) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base_tight
      hw hck hks hT hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_keyed hw hks hT hS Q W)⟩

/-- **124-bit knowledge soundness of `Profile.verifyBytesPinned` (`ultraCompact400KBZk`,
generated key, field balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (37 / 128) l out.1.1
                (pinnedBatchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base_tight
      hw hck hks hT hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_keyed hw hks hT hS Q W)⟩

/-- **124-bit knowledge soundness of `Profile.verifyBytesPinned` (binary, no fixed traces, field
balance, base-field tables)** for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base_bits_124
    {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey k sys
                P.bounds (569 / 1024) l (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((Q + N + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base_tight
      hw hck hks hnf hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    prob_le_of_min_le (hb A adv Q W hadv hload output)
      (pinned_tight_bits_124_noFixed hw hks hS Q W)⟩

/-! ## Simultaneous tight extraction (`simBound`, shipped and weak, 124 bits) -/

/-- **124-bit simultaneous knowledge soundness of `Profile.verifyBytesPinned` (binary, arbitrary
computation `E`)** for `S ≤ 2 ^ 16`, charging the baseline work `2 * NT + N`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124With
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAcceptedWith qlog P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tightWith
      (qlog := qlog) hw hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A E Q W hQ hW =>
    prob_le_of_min_le (hb A E Q W hQ hW)
      (simBound_bits_124_of_tight P.bounds.shards (fixedRootQueries starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
        (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W hS
        (two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
          (numQueries_lt_of_keyWith_toPinnedSystem hw hks))
        (pinnedSQ_le_two_mul_16 sys P.bounds _ hS))⟩

/-- **124-bit simultaneous knowledge soundness of `Profile.verifyBytesPinned` (shipped)**. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  simp only [LogInvalidAccepted_eq_with, fixedCheckOf_eq_with]
  exact verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124With
    (qlog := Stark.quotientLog) hw hck hks hT hS hma hbl hqn hqpow hcpow hadm hpinOk hmainOk
    hplainC s₀

/-- **124-bit simultaneous knowledge soundness of `Profile.verifyBytesPinnedWeak`**. -/
theorem verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 :=
  verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124With
    (qlog := fun _ => 0) hw hck hks hT hS hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀

/-- **124-bit simultaneous knowledge soundness in the setup+verifier work shape** (matching
`twoKeyTightErr` in `Ix/Cert/Aggr/RecursionPinnedTight.lean`): for any computation `E` with
`Qc = (NS + Q) + ND` and `Wc = NS * (S + 1) + W + ND * (S + 1)` where `2 * NT + N ≤ NS + ND ≤ 2 ^ 48`,
the failure probability is at most `((NS + Q) + ND + W) / 2 ^ 124`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124With
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (NS ND Q W : ℕ),
        NT + (NT + N) ≤ NS + ND → NS + ND ≤ 2 ^ 48 →
        E.QueryBound ((NS + Q) + ND) →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1))
          (NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1)) →
        prob (fun _ l => LogInvalidAcceptedWith qlog P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tightWith
      (qlog := qlog) hw hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A E NS ND Q W hLo hHi hQ hW =>
    prob_le_of_min_le (hb A E _ _ hQ hW)
      (simBound_setup_bits_124 P.bounds.shards (fixedRootQueries starkModel sys T)
        (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) NS ND Q W hS hHi
        (by omega)
        ((pinnedSQ_le_two_mul_16 sys P.bounds _ hS).trans (Nat.mul_le_mul_left 2 hLo)))⟩

/-- **124-bit simultaneous knowledge soundness in the setup+verifier work shape (shipped)**. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (NS ND Q W : ℕ),
        NT + (NT + N) ≤ NS + ND → NS + ND ≤ 2 ^ 48 →
        E.QueryBound ((NS + Q) + ND) →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1))
          (NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1)) →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ 124 := by
  simp only [LogInvalidAccepted_eq_with, fixedCheckOf_eq_with]
  exact verifyBytesPinned_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124With
    (qlog := Stark.quotientLog) hw hck hks hT hS hma hbl hqn hqpow hcpow hadm hpinOk hmainOk
    hplainC s₀

/-- **124-bit simultaneous knowledge soundness in the setup+verifier work shape (weak)**. -/
theorem verifyBytesPinnedWeak_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (NS ND Q W : ℕ),
        NT + (NT + N) ≤ NS + ND → NS + ND ≤ 2 ^ 48 →
        E.QueryBound ((NS + Q) + ND) →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1))
          (NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1)) →
        prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
          E [] ≤
          (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ 124 :=
  verifyBytesPinned_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124With
    (qlog := fun _ => 0) hw hck hks hT hS hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀

/-! ## Earlier `cBound` security levels (`QueryBound`-only checked theorems) -/

/-- **111.4-bit soundness for `verifyBytesPinned_soundness_imported_plain_field_base_checked`**
(all pinned presets, `QueryBound Q` alone without transcript load) for `S ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_soundness_imported_plain_field_base_checked_cBound_bits_111_4
    {P : Profile} {pre : Preset} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksPinnedImported pre vkBytes T false true = true)
    (hS : P.bounds.shards ≤ 2 ^ 16) :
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
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / 2 ^ (111.4 : ℝ)) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, -⟩ := keyChecksPinnedImported_spec hchk
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesPinned_soundness_imported_plain_field_base_checked hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q hadv output =>
    prob_le_of_min_le ((hb A adv Q hadv output).trans (le_of_eq (cBound_eq _ _ _ _ _).symm))
      (cBound_bits_111_4 P.bounds.shards (fixedRootQueries starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
        (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q
        (by positivity) le_rfl hS
        (two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
          (numQueries_lt_of_toPinnedSystem hw hks))
        (pinnedSQ_le_two_mul_16 sys P.bounds _ hS))⟩

/-- **117.4-bit soundness for `verifyBytesPinned_soundness_imported_plain_field_base_checked`**
(`QueryBound Q` alone) for `S ≤ 2 ^ 10`. -/
theorem verifyBytesPinned_soundness_imported_plain_field_base_checked_cBound_bits_117_4
    {P : Profile} {pre : Preset} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksPinnedImported pre vkBytes T false true = true)
    (hS : P.bounds.shards ≤ 2 ^ 10) :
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
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / 2 ^ (117.4 : ℝ)) := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, -, -⟩ := keyChecksPinnedImported_spec hchk
  obtain ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, hb⟩ :=
    verifyBytesPinned_soundness_imported_plain_field_base_checked hchk
  have hk : k' = k := Option.some.inj (hdec'.symm.trans hdec)
  subst k'
  have hs : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  subst sys'
  have hS16 : P.bounds.shards ≤ 2 ^ 16 := hS.trans (by decide)
  exact ⟨k, sys, hdec, hks, h1, h2, h3, h4, verifyM, hv, fun A adv Q hadv output =>
    prob_le_of_min_le ((hb A adv Q hadv output).trans (le_of_eq (cBound_eq _ _ _ _ _).symm))
      (cBound_bits_117_4 P.bounds.shards (fixedRootQueries starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
        (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q
        (by positivity) le_rfl hS
        (two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS16
          (numQueries_lt_of_toPinnedSystem hw hks))
        (pinnedSQ_le_two_mul_16 sys P.bounds _ hS16))⟩

end Cryptix.CertiFRI.P3.PinnedBits
