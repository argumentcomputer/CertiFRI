import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleImported
import CryptixProofs.CertiFRI.P3.VerifyBytesZkPlainBase

/-!
# The hiding single-proof verifier for an imported key: statements with base-field tables

The imported-key theorems of `P3/VerifyBytesZkSingleImported.lean` conclude statements over the
cubic extension. This file states, for hiding key bytes produced elsewhere and under the same
runnable checks on the key bytes, the fixed traces `T` and the profile, the strong statements of
the keyed theorems (`P3/VerifyBytesZkKeyedBase.lean`, `P3/VerifyBytesZkPlainBase.lean`): tuples
whose trace columns are Goldilocks-valued and, for plain zeros, Goldilocks tables of the fixed and
main traces on which every zero vanishes on every row of the trace domain, the fixed columns equal
to `T`.

Every theorem concludes, with the key `k` decoded from `vkBytes`:

1. `ImportedKeyFactsZk k sys T`: the key generated from `T` against keyed BLAKE3 is `k`, and on
   every run of the keyed experiment whose final log agrees with keyed BLAKE3 the key the
   adversary received is `k`;
2. the single-proof verifier reads `vkBytes` exactly as the bytes of `k`;
3. the bound of the keyed theorem for the experiment that generates the key from `T`.

## Main results

At `ultraCompact400KBZk`, bound
`(5 M₀ + SQ) · (3/4) / 2 ^ 128 + 3 (12 M₀ + SQ + N_T) ^ 2 / 2 ^ 257 + hybridLoss 12 (N_T + N) (N_T + Q)`:

* `verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq`: `OneShardStatementHoldsFieldLiftFixedBaseZk`;
* `verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq`: `OneShardStatementHoldsIntFixedBaseZk`;
* `verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq`:
  `OneShardStatementHoldsFieldPlainFixedBaseZk`;
* `verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq`:
  `OneShardStatementHoldsIntPlainFixedBaseZk`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  VerifyBytesZkKeyed VerifyBytesZkSingleKeyed VerifyBytesZkSingleSound

/-! ## The imported key -/

/-- **What an imported key commits to**: the key generated from the fixed traces `T` against
keyed BLAKE3 is `k`, key generation returns `KeygenZk.fixedRootZk sys T`, and on every run of the
keyed experiment whose final log agrees with keyed BLAKE3 the key the adversary received is `k`. -/
def ImportedKeyFactsZk (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    Prop :=
  KeygenZk.keygenZk k sys T = k ∧
    (keygenRootZk sys T).run keyedBlake3 = KeygenZk.fixedRootZk sys T ∧
    ∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
      (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
      (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversaryZk k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedBlake3 x = y) → KeygenZk.zkKeyWith k out.1.1 = k

/-- A key that fits the wire format, passes its checks and commits to `KeygenZk.fixedRootZk sys T`
reads back from its own bytes. -/
theorem decodeZkKey_encodeZkKey_of_fixedRoot {k : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536)
    (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    decodeZkKey (encodeZkKey k) = some k :=
  decodeZkKey_encodeZkKey k
    (by rw [← zkKeyWith_eq_self hroot]; exact zkKeyWith_wireOk hw hrw hml _) hck

/-- **The facts of an imported key**, from its checks. -/
theorem importedKeyFactsZk {k : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ImportedKeyFactsZk k sys T :=
  ⟨zkKeyWith_eq_self hroot, KeygenZkEq.run_keygenRootZk sys T,
    fun _ _ _ _ _ hout hG => by
      rw [KeygenZkEq.keyedExperimentZk_root_eq_fixedRootZk k sys T hout hG,
        zkKeyWith_eq_self hroot]⟩

/-- The single-proof verifier reads the bytes of an imported key as the bytes of the decoded
key. -/
theorem verifyBytesZkSingleOf_imported {P : Profile} {vkBytes : ByteArray} {k : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (G : DomainSep.KeyedInput → Digest) (claimsBytes proofBytes : ByteArray) :
    P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
      P.verifyBytesZkSingleOf G (encodeZkKey k) claimsBytes proofBytes :=
  verifyBytesZkSingleOf_congr_key
    (hdec.trans (decodeZkKey_encodeZkKey_of_fixedRoot hw hrw hml hck hroot).symm) _ _

/-- The template with any commitment passes the key checks when the imported key does. -/
theorem zkKeyWith_default_check {k : ZkKey} {d : Digest} (hck : k.check = true)
    (hroot : k.key.preprocessedCommit = some #[d]) :
    (KeygenZk.zkKeyWith k default).check = true := by
  rw [zkKeyWith_check k default d, zkKeyWith_eq_self hroot]
  exact hck

/-! ## At `ultraCompact400KBZk` -/

/-- **Soundness of the hiding single-proof verifier for an imported key, with lookup balance in
the field, the sender bound and base-field tuples.** The checks of
`verifyBytesZkSingle_soundness_v6zk_imported_field_sq`; the event is that an accepted single proof
on the generated key fails `OneShardStatementHoldsFieldLiftFixedBaseZk` for `T`. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq {P : Profile}
    {vkBytes : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOkZk sys T = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3) (s₀ : Digest) :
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
              hybridLoss 12 (NT + N) (NT + Q) :=
  ⟨importedKeyFactsZk hroot, verifyBytesZkSingleOf_imported hdec hw hrw hml hck hroot,
    verifyBytesZkSingle_soundness_v6zk_keyed_field_base_sq (sys := sys.withFixedCommit default)
      hw hrw hml (zkKeyWith_default_check hck hroot) (toSystem_zkKeyWith hks hroot default) hT
      hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ s₀⟩

/-- **Soundness of the hiding single-proof verifier for an imported key, with integer lookup
balance and base-field tuples.** The checks of
`verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq` and the key check of integer balance
for one shard with the profile's statement checks; the event is that an accepted single proof on
the generated key fails `OneShardStatementHoldsIntFixedBaseZk` for `T`. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq {P : Profile}
    {vkBytes : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOkZk sys T = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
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
              ¬ OneShardStatementHoldsIntFixedBaseZk starkModel sys T P.bounds
                (zkSingleOf (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
              fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) :=
  ⟨importedKeyFactsZk hroot, verifyBytesZkSingleOf_imported hdec hw hrw hml hck hroot,
    verifyBytesZkSingle_soundness_v6zk_keyed_int_base_sq (sys := sys.withFixedCommit default)
      hw hrw hml (zkKeyWith_default_check hck hroot) (toSystem_zkKeyWith hks hroot default) hT
      hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt s₀⟩

/-- **Soundness of the hiding single-proof verifier for an imported key, with every zero enforced
on every row, base-field tables and balance in the field.** The checks of
`verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq` and a key whose zeros are plain; the
event is that an accepted single proof on the generated key fails
`OneShardStatementHoldsFieldPlainFixedBaseZk` for `T`: Goldilocks tables of the fixed and main
traces on the trace domain, the fixed tables equal to `T`, on which every zero vanishes on every
row. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq {P : Profile}
    {vkBytes : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOkZk sys T = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              hybridLoss 12 (NT + N) (NT + Q) :=
  ⟨importedKeyFactsZk hroot, verifyBytesZkSingleOf_imported hdec hw hrw hml hck hroot,
    verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_sq
      (sys := sys.withFixedCommit default)
      hw hrw hml (zkKeyWith_default_check hck hroot) (toSystem_zkKeyWith hks hroot default) hT
      hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hplainC s₀⟩

/-- **Soundness of the hiding single-proof verifier for an imported key, with every zero enforced
on every row, base-field tables and integer lookup balance.** The checks of
`verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq` and a key whose zeros are plain; the
event is that an accepted single proof on the generated key fails
`OneShardStatementHoldsIntPlainFixedBaseZk` for `T`. Same bound. -/
theorem verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq {P : Profile}
    {vkBytes : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOkZk sys T = true)
    (hroot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hfix1 : ((List.range sys.circuits.size).any fun ci =>
      (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = FriParams.ultraCompact400KBZk)
    (hlb : k.key.params.logBlowup = 4) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    (hB : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds)) ≤
      3 * Goldilocks.order ^ 3)
    (hG : 4 * 2 ^ 128 * (10 * (2 * itemBound sys P.bounds.toBounds *
      lenBound sys P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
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
              hybridLoss 12 (NT + N) (NT + Q) :=
  ⟨importedKeyFactsZk hroot, verifyBytesZkSingleOf_imported hdec hw hrw hml hck hroot,
    verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_sq
      (sys := sys.withFixedCommit default)
      hw hrw hml (zkKeyWith_default_check hck hroot) (toSystem_zkKeyWith hks hroot default) hT
      hfix1 hfriP hlb hcap hplain hfixed hheightOk hNp hB hG hC hZ hkey hstmt hplainC s₀⟩

end Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported
