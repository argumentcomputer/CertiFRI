import CryptixProofs.CertiFRI.P3.ZkKeyChecks
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleImportedPreset

/-!
# The checker of imported hiding keys at every hiding preset

The executable presets `HidingPreset` of the checker (`Cryptix/CertiFRI/P3/ZkKeyChecks.lean`) name the
presets `ZkPreset` of the theorems (`P3/GoldilocksExt3ZkPreset.lean`), with the same FRI parameters
and list bound (`HidingPreset.zk`). A checker that returns `true` at the preset `pre` gives every
hypothesis of the imported-key theorems at `pre.zk`, and the imported-key theorems with base-field
tables hold under it at every preset.

## Main results

* `verifyBytesZkSingle_soundness_v6zk_imported_{field_base,plain_field_base,plain_int_base}_preset_sq_checked`.
-/

namespace Cryptix.CertiFRI.P3.ZkKeyChecksSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  VerifyBytesZkKeyed VerifyBytesZkSingleKeyed VerifyBytesZkSingleSound VerifyBytesZkSingleImported

/-- The preset of the theorems an executable preset names. -/
noncomputable def _root_.Cryptix.CertiFRI.Stark.HidingPreset.zk : HidingPreset → ZkPreset
  | .ultra => ZkPreset.ultra
  | .balanced => ZkPreset.balanced
  | .fast => ZkPreset.fast
  | .ultraLb5 => ZkPreset.ultraLb5
  | .balancedLb5 => ZkPreset.balancedLb5
  | .fastLb5 => ZkPreset.fastLb5

theorem _root_.Cryptix.CertiFRI.Stark.HidingPreset.zk_fri (pre : HidingPreset) : pre.zk.fri = pre.fri := by
  cases pre <;> rfl

theorem _root_.Cryptix.CertiFRI.Stark.HidingPreset.zk_L (pre : HidingPreset) : pre.zk.L = pre.listBound := by
  cases pre <;> rfl

variable {P : Profile} {pre : HidingPreset} {vkBytes : ByteArray} {k : ZkKey}
  {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {balance plain : Bool}

theorem zk_hfriP (H : ZkImportedHyps P pre vkBytes k sys T balance plain) :
    P.fri = pre.zk.fri :=
  H.hfriP.trans pre.zk_fri.symm

theorem zk_hlb (H : ZkImportedHyps P pre vkBytes k sys T balance plain) :
    k.key.params.logBlowup = pre.zk.fri.logBlowup := by
  rw [pre.zk_fri]; exact H.hlb

theorem zk_hB (H : ZkImportedHyps P pre vkBytes k sys T balance plain) :
    4 * 2 ^ 128 * (pre.zk.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3 := by
  rw [pre.zk_L]; exact H.hB

theorem zk_hG (H : ZkImportedHyps P pre vkBytes k sys T balance plain) :
    4 * 2 ^ 128 * (pre.zk.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3 := by
  rw [pre.zk_L]; exact H.hG

theorem zk_hC (H : ZkImportedHyps P pre vkBytes k sys T balance plain) :
    4 * 2 ^ 128 * (pre.zk.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 := by
  rw [pre.zk_L]; exact H.hC

theorem zk_hZ (H : ZkImportedHyps P pre vkBytes k sys T balance plain) :
    4 * 2 ^ 128 * (pre.zk.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3 := by
  rw [pre.zk_L]; exact H.hZ

/-- **Soundness of the hiding single-proof verifier for imported key bytes that pass the checker,
with lookup balance in the field, the sender bound and base-field tuples**:
`verifyBytesZkSingle_soundness_v6zk_imported_field_base_preset_sq` with the checker at
the preset `pre` as the only hypothesis on the key bytes, the fixed traces and the
profile. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_field_base_preset_sq_checked {P : Profile}
    (pre : HidingPreset) {vkBytes : ByteArray} {T : FixedTrace Goldilocks} {balance plain : Bool}
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T balance plain = true) :
    ∃ (k : ZkKey) (sys : System Goldilocks Digest),
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ImportedKeyFactsZk k sys T ∧
      (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes proofBytes : ByteArray),
        P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
          P.verifyBytesZkSingleOf G (encodeZkKey k) claimsBytes proofBytes) ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OneShardStatementHoldsFieldLiftFixedBaseZk starkModel sys T P.bounds
                  (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  exact ⟨k, sys, H.hdec, H.hks,
    verifyBytesZkSingle_soundness_v6zk_imported_field_base_preset_sq H.hdec H.hw H.hrw H.hml H.hck H.hks
      H.hT H.hroot H.hfix1 pre.zk (zk_hfriP H) (zk_hlb H) H.hcap H.hplain H.hfixed H.hheightOk H.hNp (zk_hB H) (zk_hG H)
      (zk_hC H) (zk_hZ H) default⟩

/-- **Soundness of the hiding single-proof verifier for imported key bytes that pass the checker
with `plain`, with every zero enforced on every row, base-field tables and balance in the
field**: `verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_preset_sq` under the checker. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_preset_sq_checked {P : Profile}
    (pre : HidingPreset) {vkBytes : ByteArray} {T : FixedTrace Goldilocks} {balance : Bool}
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T balance true = true) :
    ∃ (k : ZkKey) (sys : System Goldilocks Digest),
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ImportedKeyFactsZk k sys T ∧
      (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes proofBytes : ByteArray),
        P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
          P.verifyBytesZkSingleOf G (encodeZkKey k) claimsBytes proofBytes) ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                  Goldilocks.toZMod P.bounds
                  (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  exact ⟨k, sys, H.hdec, H.hks,
    verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_preset_sq H.hdec H.hw H.hrw H.hml H.hck
      H.hks H.hT H.hroot H.hfix1 pre.zk (zk_hfriP H) (zk_hlb H) H.hcap H.hplain H.hfixed H.hheightOk H.hNp (zk_hB H)
      (zk_hG H) (zk_hC H) (zk_hZ H) (H.hplainC rfl) default⟩

/-- **Soundness of the hiding single-proof verifier for imported key bytes that pass the checker
with `balance` and `plain`, with every zero enforced on every row, base-field tables and integer
lookup balance**: `verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_preset_sq` under the
checker. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_preset_sq_checked {P : Profile}
    (pre : HidingPreset) {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T true true = true) :
    ∃ (k : ZkKey) (sys : System Goldilocks Digest),
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ImportedKeyFactsZk k sys T ∧
      (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes proofBytes : ByteArray),
        P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
          P.verifyBytesZkSingleOf G (encodeZkKey k) claimsBytes proofBytes) ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OneShardStatementHoldsIntPlainFixedBaseZk starkModel sys T
                  Goldilocks.toZMod P.bounds
                  (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨k, sys, H⟩ := zkKeyChecksSingleImported_sound hchk
  exact ⟨k, sys, H.hdec, H.hks,
    verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_preset_sq H.hdec H.hw H.hrw H.hml H.hck
      H.hks H.hT H.hroot H.hfix1 pre.zk (zk_hfriP H) (zk_hlb H) H.hcap H.hplain H.hfixed H.hheightOk H.hNp (zk_hB H)
      (zk_hG H) (zk_hC H) (zk_hZ H) (H.hkey rfl) (H.hstmt rfl) (H.hplainC rfl) default⟩


end Cryptix.CertiFRI.P3.ZkKeyChecksSound
