import CryptixProofs.CertiFRI.P3.ZkKeyChecksPreset
import CryptixProofs.CertiFRI.P3.VerifyCompactZkBytesImportedPreset

/-!
# The checker of imported hiding keys for the compact hiding verifier

The imported-key theorems of the compact hiding verifier at every hiding preset
(`P3/VerifyCompactZkBytesImportedPreset.lean`), restated with the checker of imported hiding keys
(`Cryptix/CertiFRI/P3/ZkKeyChecks.lean`) at the preset `pre` as the only hypothesis on the key bytes, the
fixed traces and the profile, as `P3/ZkKeyChecksPreset.lean` does for the bincode hiding verifier.

## Main results

* `verifyCompactZkBytes_soundness_v6zk_imported_{field_base,int_base}_preset_sq_checked`,
  `verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked`,
  `verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq_checked`.
-/

namespace Cryptix.CertiFRI.P3.ZkKeyChecksSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  VerifyBytesZkKeyed VerifyBytesZkSingleKeyed VerifyBytesZkSingleSound VerifyBytesZkSingleImported
  CompactZkTransfer VerifyCompactZkBytes

/-- **Soundness of the hiding compact verifier for imported key bytes that pass the checker, with
lookup balance in the field, the sender bound and base-field tuples**:
`verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq` with the checker at the preset
`pre` as the only hypothesis on the key bytes, the fixed traces and the profile. -/
theorem verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq_checked
    {P : Profile} (pre : HidingPreset) {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    {balance plain : Bool}
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T balance plain = true) :
    ∃ (k : ZkKey) (sys : System Goldilocks Digest),
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ImportedKeyFactsZk k sys T ∧
      (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
          P.verifyCompactZkBytesOf G (encodeZkKey k) claimsBytes compactBytes) ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OneShardStatementHoldsFieldLiftFixedBaseZk starkModel sys T P.bounds
                  (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  exact ⟨k, sys, H.hdec, H.hks,
    verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq H.hdec H.hw H.hrw H.hml
      H.hck H.hks H.hT H.hroot H.hfix1 pre.zk (zk_hfriP H) (zk_hlb H) H.hcap H.hplain H.hfixed
      H.hheightOk H.hNp (zk_hB H) (zk_hG H) (zk_hC H) (zk_hZ H)
      default⟩

/-- **Soundness of the hiding compact verifier for imported key bytes that pass the checker, with
integer lookup balance and base-field tuples (the checker with `balance`)**:
`verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq` with the checker at the preset
`pre` as the only hypothesis on the key bytes, the fixed traces and the profile. -/
theorem verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq_checked
    {P : Profile} (pre : HidingPreset) {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    {plain : Bool}
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T true plain = true) :
    ∃ (k : ZkKey) (sys : System Goldilocks Digest),
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ImportedKeyFactsZk k sys T ∧
      (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
          P.verifyCompactZkBytesOf G (encodeZkKey k) claimsBytes compactBytes) ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OneShardStatementHoldsIntFixedBaseZk starkModel sys T P.bounds
                  (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  exact ⟨k, sys, H.hdec, H.hks,
    verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq H.hdec H.hw H.hrw H.hml
      H.hck H.hks H.hT H.hroot H.hfix1 pre.zk (zk_hfriP H) (zk_hlb H) H.hcap H.hplain H.hfixed
      H.hheightOk H.hNp (zk_hB H) (zk_hG H) (zk_hC H) (zk_hZ H) (H.hkey rfl) (H.hstmt rfl)
      default⟩

/-- **Soundness of the hiding compact verifier for imported key bytes that pass the checker, with
every zero enforced on every row, base-field tables and balance in the field (the checker with
`plain`)**: `verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq` with the
checker at the preset `pre` as the only hypothesis on the key bytes, the fixed traces and the
profile. -/
theorem verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked
    {P : Profile} (pre : HidingPreset) {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    {balance : Bool}
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T balance true = true) :
    ∃ (k : ZkKey) (sys : System Goldilocks Digest),
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ImportedKeyFactsZk k sys T ∧
      (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
          P.verifyCompactZkBytesOf G (encodeZkKey k) claimsBytes compactBytes) ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                  Goldilocks.toZMod P.bounds
                  (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  exact ⟨k, sys, H.hdec, H.hks,
    verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq H.hdec H.hw
      H.hrw H.hml H.hck H.hks H.hT H.hroot H.hfix1 pre.zk (zk_hfriP H) (zk_hlb H) H.hcap H.hplain
      H.hfixed
      H.hheightOk H.hNp (zk_hB H) (zk_hG H) (zk_hC H) (zk_hZ H) (H.hplainC rfl)
      default⟩

/-- **Soundness of the hiding compact verifier for imported key bytes that pass the checker, with
every zero enforced on every row, base-field tables and integer lookup balance (the checker with
`balance` and `plain`)**: `verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq`
with the checker at the preset `pre` as the only hypothesis on the key bytes, the fixed traces and
the profile. -/
theorem verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq_checked
    {P : Profile} (pre : HidingPreset) {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T true true = true) :
    ∃ (k : ZkKey) (sys : System Goldilocks Digest),
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ImportedKeyFactsZk k sys T ∧
      (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
          P.verifyCompactZkBytesOf G (encodeZkKey k) claimsBytes compactBytes) ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OneShardStatementHoldsIntPlainFixedBaseZk starkModel sys T
                  Goldilocks.toZMod P.bounds
                  (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  exact ⟨k, sys, H.hdec, H.hks,
    verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq H.hdec H.hw
      H.hrw H.hml H.hck H.hks H.hT H.hroot H.hfix1 pre.zk (zk_hfriP H) (zk_hlb H) H.hcap H.hplain
      H.hfixed
      H.hheightOk H.hNp (zk_hB H) (zk_hG H) (zk_hC H) (zk_hZ H) (H.hkey rfl) (H.hstmt rfl)
      (H.hplainC rfl) default⟩

end Cryptix.CertiFRI.P3.ZkKeyChecksSound
