import CryptixProofs.CertiFRI.P3.VerifyCompactZkBytesImportedBase
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleImportedPreset
import CryptixProofs.CertiFRI.P3.VerifyCompactZkBytesPreset

/-!
# Hiding compact proofs for an imported key at any hiding preset

The theorems of `P3/VerifyCompactZkBytesImportedBase.lean` at every hiding preset `pr : ZkPreset`
(`P3/GoldilocksExt3ZkPreset.lean`), from the keyed theorems for compact bytes at a preset
(`P3/VerifyCompactZkBytesPreset.lean`): the same checks on the key bytes and the fixed traces `T`,
the profile's FRI parameters those of the preset (`hfriP : P.fri = pr.fri`) and the numeric checks
at the preset's list bound `pr.L`, and the same conclusions and bound.

## Main results

* `verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq`:
  `OneShardStatementHoldsFieldLiftFixedBaseZk`;
* `verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq`:
  `OneShardStatementHoldsIntFixedBaseZk`;
* `verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq`:
  `OneShardStatementHoldsFieldPlainFixedBaseZk`;
* `verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq`:
  `OneShardStatementHoldsIntPlainFixedBaseZk`.
-/

namespace Cryptix.CertiFRI.P3.VerifyCompactZkBytes

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  VerifyBytesZkKeyed VerifyBytesZkSingleKeyed VerifyBytesZkSingleSound VerifyBytesZkSingleImported
  CompactZkTransfer

/-- **Soundness of the hiding compact verifier for an imported key, with lookup balance in
the field, the sender bound and base-field tuples.** The checks of
`verifyCompactZkBytes_soundness_v6zk_imported_field_sq`, at the preset `pr`; the event is that an accepted compact proof
on the generated key fails `OneShardStatementHoldsFieldLiftFixedBaseZk` for `T`. Same bound. -/
theorem verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq {P : Profile}
    {vkBytes : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOkZk sys T = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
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
              hybridLoss 12 (NT + N) (NT + Q) :=
  ⟨importedKeyFactsZk hroot, verifyCompactZkBytesOf_imported hdec hw hrw hml hck hroot,
    verifyCompactZkBytes_soundness_v6zk_keyed_field_base_preset_sq
      (sys := sys.withFixedCommit default)
      hw hrw hml (zkKeyWith_default_check hck hroot) (toSystem_zkKeyWith hks hroot default) hT
      hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀⟩

/-- **Soundness of the hiding compact verifier for an imported key, with integer lookup
balance and base-field tuples.** The checks of
`verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq` and the key check of integer balance
for one shard with the profile's statement checks; the event is that an accepted compact proof on
the generated key fails `OneShardStatementHoldsIntFixedBaseZk` for `T`. Same bound. -/
theorem verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq {P : Profile}
    {vkBytes : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOkZk sys T = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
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
              hybridLoss 12 (NT + N) (NT + Q) :=
  ⟨importedKeyFactsZk hroot, verifyCompactZkBytesOf_imported hdec hw hrw hml hck hroot,
    verifyCompactZkBytes_soundness_v6zk_keyed_int_base_preset_sq
      (sys := sys.withFixedCommit default)
      hw hrw hml (zkKeyWith_default_check hck hroot) (toSystem_zkKeyWith hks hroot default) hT
      hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀⟩

/-- **Soundness of the hiding compact verifier for an imported key, with every zero enforced
on every row, base-field tables and balance in the field.** The checks of
`verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq` and a key whose zeros are plain; the
event is that an accepted compact proof on the generated key fails
`OneShardStatementHoldsFieldPlainFixedBaseZk` for `T`: Goldilocks tables of the fixed and main
traces on the trace domain, the fixed tables equal to `T`, on which every zero vanishes on every
row. Same bound. -/
theorem verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq {P : Profile}
    {vkBytes : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOkZk sys T = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              hybridLoss 12 (NT + N) (NT + Q) :=
  ⟨importedKeyFactsZk hroot, verifyCompactZkBytesOf_imported hdec hw hrw hml hck hroot,
    verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_preset_sq
      (sys := sys.withFixedCommit default)
      hw hrw hml (zkKeyWith_default_check hck hroot) (toSystem_zkKeyWith hks hroot default) hT
      hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hplainC s₀⟩

/-- **Soundness of the hiding compact verifier for an imported key, with every zero enforced
on every row, base-field tables and integer lookup balance.** The checks of
`verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq` and a key whose zeros are plain; the
event is that an accepted compact proof on the generated key fails
`OneShardStatementHoldsIntPlainFixedBaseZk` for `T`. Same bound. -/
theorem verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq {P : Profile}
    {vkBytes : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOkZk sys T = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (pr : ZkPreset) (hfriP : P.fri = pr.fri)
    (hlb : k.key.params.logBlowup = pr.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (pr.L * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pr.L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (pr.L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              hybridLoss 12 (NT + N) (NT + Q) :=
  ⟨importedKeyFactsZk hroot, verifyCompactZkBytesOf_imported hdec hw hrw hml hck hroot,
    verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq
      (sys := sys.withFixedCommit default)
      hw hrw hml (zkKeyWith_default_check hck hroot) (toSystem_zkKeyWith hks hroot default) hT
      hfix1 pr hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt hplainC s₀⟩

end Cryptix.CertiFRI.P3.VerifyCompactZkBytes
