import CryptixProofs.CertiFRI.P3.ZkKeyChecksPreset
import CryptixProofs.CertiFRI.P3.VerifyCompactZkBytesImportedPreset

/-!
# Axiom audit and statement locks of the imported-key hiding theorems

Pins the axioms (`#print axioms`) and locks the statements (`#check @` for theorems, `#print` for
the definitions they read) of the hiding single-proof theorems for imported keys with base-field
tables: bincode at `ultraCompact400KBZk` and at every hiding preset
(`P3/VerifyBytesZkSingleImported{Base,Preset}.lean`), compact at both
(`P3/VerifyCompactZkBytesImported{Base,Preset}.lean`), and the checker of imported hiding keys with
the theorems under it (`Cryptix/CertiFRI/P3/ZkKeyChecks.lean`, `P3/ZkKeyChecks{,Preset}.lean`). Written by
`scripts/gen-locks.sh --axioms`; the file builds exactly when no locked statement has changed and
every pinned constant depends on the standard axioms only.
-/

namespace Cryptix.CertiFRI.Audit128

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk : P3.Wire.ZkKey →
  Stark.System P3.Goldilocks P3.Digest → Exec.Stark.FixedTrace P3.Goldilocks → Prop :=
fun k sys T =>
  P3.KeygenZk.keygenZk k sys T = k ∧
    Oracle.OracleComp.run P3.keyedBlake3 (P3.VerifyBytesZkKeyed.keygenRootZk sys T) = P3.KeygenZk.fixedRootZk sys T ∧
      ∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
        (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
        (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
        (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv) attempt).Outcome [] out
            l →
          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
              List.dlookup x l = some y → P3.keyedBlake3 x = y) →
            P3.KeygenZk.zkKeyWith k out.1.1 = k
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk

/--
info: @P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    P.fri = FriParams.ultraCompact400KBZk →
                      k.key.params.logBlowup = 4 →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 *
                                            (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          ∀ (s₀ : P3.Digest),
                                            P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                              (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                  (claimsBytes proofBytes : ByteArray),
                                                  P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                                                    P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                      proofBytes) ∧
                                                have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                have NT :=
                                                  Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                                have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                ∃ verifyM,
                                                  P3.ByteLink.ComputesByteVerifier
                                                      (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                      (NT + N) verifyM ∧
                                                    ∀ (A : Type)
                                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                      (Q : ℕ),
                                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                        ∀ (output : A → ByteArray × ByteArray),
                                                          Oracle.OracleComp.prob
                                                              (fun out l =>
                                                                (∃ G,
                                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                        List.dlookup x l = some y → G x = y) ∧
                                                                      P.verifyBytesZkSingleOf G
                                                                          (P3.Wire.encodeZkKey
                                                                            (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                          (output out.1.2).1 (output out.1.2).2 =
                                                                        true) ∧
                                                                  ¬Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk
                                                                      P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                      (Exec.Stark.SAttemptPrunedZk.preamble
                                                                        (P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                          (output out.1.2).1 (output out.1.2).2)))
                                                              (P3.ByteLink.byteExperiment verifyM
                                                                (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                                fun p =>
                                                                (p.1,
                                                                  P3.VerifyBytesZkSingleSound.zkSingleOf (output p.2).1
                                                                    (output p.2).2))
                                                              [] ≤
                                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                  2 ^ 257 +
                                                              P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq

/--
info: @P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    P.fri = FriParams.ultraCompact400KBZk →
                      k.key.params.logBlowup = 4 →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 *
                                            (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                            P.statementChecks = true →
                                              ∀ (s₀ : P3.Digest),
                                                P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                      (claimsBytes proofBytes : ByteArray),
                                                      P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                                                        P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                          proofBytes) ∧
                                                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                    have NT :=
                                                      Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                                    have SQ :=
                                                      Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                    ∃ verifyM,
                                                      P3.ByteLink.ComputesByteVerifier
                                                          (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                          (NT + N) verifyM ∧
                                                        ∀ (A : Type)
                                                          (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                          (Q : ℕ),
                                                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                            ∀ (output : A → ByteArray × ByteArray),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    (∃ G,
                                                                        (∀ (x : P3.DomainSep.KeyedInput)
                                                                            (y : P3.Digest),
                                                                            List.dlookup x l = some y → G x = y) ∧
                                                                          P.verifyBytesZkSingleOf G
                                                                              (P3.Wire.encodeZkKey
                                                                                (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                              (output out.1.2).1 (output out.1.2).2 =
                                                                            true) ∧
                                                                      ¬Exec.Stark.OneShardStatementHoldsIntFixedBaseZk
                                                                          P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                          (Exec.Stark.SAttemptPrunedZk.preamble
                                                                            (P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                              (output out.1.2).1 (output out.1.2).2)))
                                                                  (P3.ByteLink.byteExperiment verifyM
                                                                    (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                                    fun p =>
                                                                    (p.1,
                                                                      P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                        (output p.2).1 (output p.2).2))
                                                                  [] ≤
                                                                ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                    3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                      2 ^ 257 +
                                                                  P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq

/--
info: @P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    P.fri = FriParams.ultraCompact400KBZk →
                      k.key.params.logBlowup = 4 →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 *
                                            (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          Stark.Admissible.constraintsPlainOk sys = true →
                                            ∀ (s₀ : P3.Digest),
                                              P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                    (claimsBytes proofBytes : ByteArray),
                                                    P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                                                      P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                        proofBytes) ∧
                                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                  have NT :=
                                                    Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                                  have SQ :=
                                                    Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                  ∃ verifyM,
                                                    P3.ByteLink.ComputesByteVerifier
                                                        (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                        (NT + N) verifyM ∧
                                                      ∀ (A : Type)
                                                        (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                        (Q : ℕ),
                                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                          ∀ (output : A → ByteArray × ByteArray),
                                                            Oracle.OracleComp.prob
                                                                (fun out l =>
                                                                  (∃ G,
                                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                          List.dlookup x l = some y → G x = y) ∧
                                                                        P.verifyBytesZkSingleOf G
                                                                            (P3.Wire.encodeZkKey
                                                                              (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                            (output out.1.2).1 (output out.1.2).2 =
                                                                          true) ∧
                                                                    ¬Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk
                                                                        P3.GoldilocksExt3.starkModel sys T
                                                                        P3.Goldilocks.toZMod P.bounds
                                                                        (Exec.Stark.SAttemptPrunedZk.preamble
                                                                          (P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                            (output out.1.2).1 (output out.1.2).2)))
                                                                (P3.ByteLink.byteExperiment verifyM
                                                                  (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                                  fun p =>
                                                                  (p.1,
                                                                    P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                      (output p.2).1 (output p.2).2))
                                                                [] ≤
                                                              ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                  3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                    2 ^ 257 +
                                                                P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq

/--
info: @P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    P.fri = FriParams.ultraCompact400KBZk →
                      k.key.params.logBlowup = 4 →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 *
                                            (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                            P.statementChecks = true →
                                              Stark.Admissible.constraintsPlainOk sys = true →
                                                ∀ (s₀ : P3.Digest),
                                                  P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                        (claimsBytes proofBytes : ByteArray),
                                                        P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                                                          P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                            proofBytes) ∧
                                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                      have NT :=
                                                        Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys
                                                          T;
                                                      have SQ :=
                                                        Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                      ∃ verifyM,
                                                        P3.ByteLink.ComputesByteVerifier
                                                            (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                            (NT + N) verifyM ∧
                                                          ∀ (A : Type)
                                                            (adv :
                                                              ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                            (Q : ℕ),
                                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                              ∀ (output : A → ByteArray × ByteArray),
                                                                Oracle.OracleComp.prob
                                                                    (fun out l =>
                                                                      (∃ G,
                                                                          (∀ (x : P3.DomainSep.KeyedInput)
                                                                              (y : P3.Digest),
                                                                              List.dlookup x l = some y → G x = y) ∧
                                                                            P.verifyBytesZkSingleOf G
                                                                                (P3.Wire.encodeZkKey
                                                                                  (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                                (output out.1.2).1 (output out.1.2).2 =
                                                                              true) ∧
                                                                        ¬Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk
                                                                            P3.GoldilocksExt3.starkModel sys T
                                                                            P3.Goldilocks.toZMod P.bounds
                                                                            (Exec.Stark.SAttemptPrunedZk.preamble
                                                                              (P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                                (output out.1.2).1 (output out.1.2).2)))
                                                                    (P3.ByteLink.byteExperiment verifyM
                                                                      (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T
                                                                        adv)
                                                                      fun p =>
                                                                      (p.1,
                                                                        P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                          (output p.2).1 (output p.2).2))
                                                                    [] ≤
                                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                      3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                        2 ^ 257 +
                                                                    P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq

/--
info: @P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_field_base_preset_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    ∀ (pr : P3.GoldilocksExt3.ZkPreset),
                      P.fri = pr.fri →
                        k.key.params.logBlowup = pr.fri.logBlowup →
                          0 < sys.fri.maxLogArity →
                            (∀ c ∈ sys.circuits, c.LookupsPlain) →
                              sys.FixedOk →
                                sys.HeightOk →
                                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                    4 * 2 ^ 128 * (pr.L * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L *
                                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 * (pr.L * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          4 * 2 ^ 128 *
                                                (pr.L * Exec.Stark.zetaBoundZkMasked sys +
                                                  Exec.Stark.cosetBoundZk sys) ≤
                                              3 * P3.Goldilocks.order ^ 3 →
                                            ∀ (s₀ : P3.Digest),
                                              P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                    (claimsBytes proofBytes : ByteArray),
                                                    P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                                                      P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                        proofBytes) ∧
                                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                  have NT :=
                                                    Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                                  have SQ :=
                                                    Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                  ∃ verifyM,
                                                    P3.ByteLink.ComputesByteVerifier
                                                        (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                        (NT + N) verifyM ∧
                                                      ∀ (A : Type)
                                                        (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                        (Q : ℕ),
                                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                          ∀ (output : A → ByteArray × ByteArray),
                                                            Oracle.OracleComp.prob
                                                                (fun out l =>
                                                                  (∃ G,
                                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                          List.dlookup x l = some y → G x = y) ∧
                                                                        P.verifyBytesZkSingleOf G
                                                                            (P3.Wire.encodeZkKey
                                                                              (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                            (output out.1.2).1 (output out.1.2).2 =
                                                                          true) ∧
                                                                    ¬Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk
                                                                        P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                        (Exec.Stark.SAttemptPrunedZk.preamble
                                                                          (P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                            (output out.1.2).1 (output out.1.2).2)))
                                                                (P3.ByteLink.byteExperiment verifyM
                                                                  (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                                  fun p =>
                                                                  (p.1,
                                                                    P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                      (output p.2).1 (output p.2).2))
                                                                [] ≤
                                                              ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                  3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                    2 ^ 257 +
                                                                P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_field_base_preset_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_field_base_preset_sq

/--
info: @P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_int_base_preset_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    ∀ (pr : P3.GoldilocksExt3.ZkPreset),
                      P.fri = pr.fri →
                        k.key.params.logBlowup = pr.fri.logBlowup →
                          0 < sys.fri.maxLogArity →
                            (∀ c ∈ sys.circuits, c.LookupsPlain) →
                              sys.FixedOk →
                                sys.HeightOk →
                                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                    4 * 2 ^ 128 * (pr.L * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L *
                                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 * (pr.L * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          4 * 2 ^ 128 *
                                                (pr.L * Exec.Stark.zetaBoundZkMasked sys +
                                                  Exec.Stark.cosetBoundZk sys) ≤
                                              3 * P3.Goldilocks.order ^ 3 →
                                            Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                              P.statementChecks = true →
                                                ∀ (s₀ : P3.Digest),
                                                  P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                        (claimsBytes proofBytes : ByteArray),
                                                        P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                                                          P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                            proofBytes) ∧
                                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                      have NT :=
                                                        Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys
                                                          T;
                                                      have SQ :=
                                                        Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                      ∃ verifyM,
                                                        P3.ByteLink.ComputesByteVerifier
                                                            (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                            (NT + N) verifyM ∧
                                                          ∀ (A : Type)
                                                            (adv :
                                                              ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                            (Q : ℕ),
                                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                              ∀ (output : A → ByteArray × ByteArray),
                                                                Oracle.OracleComp.prob
                                                                    (fun out l =>
                                                                      (∃ G,
                                                                          (∀ (x : P3.DomainSep.KeyedInput)
                                                                              (y : P3.Digest),
                                                                              List.dlookup x l = some y → G x = y) ∧
                                                                            P.verifyBytesZkSingleOf G
                                                                                (P3.Wire.encodeZkKey
                                                                                  (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                                (output out.1.2).1 (output out.1.2).2 =
                                                                              true) ∧
                                                                        ¬Exec.Stark.OneShardStatementHoldsIntFixedBaseZk
                                                                            P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                            (Exec.Stark.SAttemptPrunedZk.preamble
                                                                              (P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                                (output out.1.2).1 (output out.1.2).2)))
                                                                    (P3.ByteLink.byteExperiment verifyM
                                                                      (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T
                                                                        adv)
                                                                      fun p =>
                                                                      (p.1,
                                                                        P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                          (output p.2).1 (output p.2).2))
                                                                    [] ≤
                                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                      3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                        2 ^ 257 +
                                                                    P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_int_base_preset_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_int_base_preset_sq

/--
info: @P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_preset_sq : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    ∀ (pr : P3.GoldilocksExt3.ZkPreset),
                      P.fri = pr.fri →
                        k.key.params.logBlowup = pr.fri.logBlowup →
                          0 < sys.fri.maxLogArity →
                            (∀ c ∈ sys.circuits, c.LookupsPlain) →
                              sys.FixedOk →
                                sys.HeightOk →
                                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                    4 * 2 ^ 128 * (pr.L * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L *
                                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 * (pr.L * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          4 * 2 ^ 128 *
                                                (pr.L * Exec.Stark.zetaBoundZkMasked sys +
                                                  Exec.Stark.cosetBoundZk sys) ≤
                                              3 * P3.Goldilocks.order ^ 3 →
                                            Stark.Admissible.constraintsPlainOk sys = true →
                                              ∀ (s₀ : P3.Digest),
                                                P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                      (claimsBytes proofBytes : ByteArray),
                                                      P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                                                        P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                          proofBytes) ∧
                                                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                    have NT :=
                                                      Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                                    have SQ :=
                                                      Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                    ∃ verifyM,
                                                      P3.ByteLink.ComputesByteVerifier
                                                          (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                          (NT + N) verifyM ∧
                                                        ∀ (A : Type)
                                                          (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                          (Q : ℕ),
                                                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                            ∀ (output : A → ByteArray × ByteArray),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    (∃ G,
                                                                        (∀ (x : P3.DomainSep.KeyedInput)
                                                                            (y : P3.Digest),
                                                                            List.dlookup x l = some y → G x = y) ∧
                                                                          P.verifyBytesZkSingleOf G
                                                                              (P3.Wire.encodeZkKey
                                                                                (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                              (output out.1.2).1 (output out.1.2).2 =
                                                                            true) ∧
                                                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk
                                                                          P3.GoldilocksExt3.starkModel sys T
                                                                          P3.Goldilocks.toZMod P.bounds
                                                                          (Exec.Stark.SAttemptPrunedZk.preamble
                                                                            (P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                              (output out.1.2).1 (output out.1.2).2)))
                                                                  (P3.ByteLink.byteExperiment verifyM
                                                                    (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                                    fun p =>
                                                                    (p.1,
                                                                      P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                        (output p.2).1 (output p.2).2))
                                                                  [] ≤
                                                                ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                    3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                      2 ^ 257 +
                                                                  P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_preset_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_preset_sq

/--
info: @P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_preset_sq : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    ∀ (pr : P3.GoldilocksExt3.ZkPreset),
                      P.fri = pr.fri →
                        k.key.params.logBlowup = pr.fri.logBlowup →
                          0 < sys.fri.maxLogArity →
                            (∀ c ∈ sys.circuits, c.LookupsPlain) →
                              sys.FixedOk →
                                sys.HeightOk →
                                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                    4 * 2 ^ 128 * (pr.L * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L *
                                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 * (pr.L * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          4 * 2 ^ 128 *
                                                (pr.L * Exec.Stark.zetaBoundZkMasked sys +
                                                  Exec.Stark.cosetBoundZk sys) ≤
                                              3 * P3.Goldilocks.order ^ 3 →
                                            Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                              P.statementChecks = true →
                                                Stark.Admissible.constraintsPlainOk sys = true →
                                                  ∀ (s₀ : P3.Digest),
                                                    P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                      (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                          (claimsBytes proofBytes : ByteArray),
                                                          P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                                                            P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k)
                                                              claimsBytes proofBytes) ∧
                                                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                        have NT :=
                                                          Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys
                                                            T;
                                                        have SQ :=
                                                          Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                        ∃ verifyM,
                                                          P3.ByteLink.ComputesByteVerifier
                                                              (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys
                                                                T)
                                                              (NT + N) verifyM ∧
                                                            ∀ (A : Type)
                                                              (adv :
                                                                ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                              (Q : ℕ),
                                                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                                ∀ (output : A → ByteArray × ByteArray),
                                                                  Oracle.OracleComp.prob
                                                                      (fun out l =>
                                                                        (∃ G,
                                                                            (∀ (x : P3.DomainSep.KeyedInput)
                                                                                (y : P3.Digest),
                                                                                List.dlookup x l = some y → G x = y) ∧
                                                                              P.verifyBytesZkSingleOf G
                                                                                  (P3.Wire.encodeZkKey
                                                                                    (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                                  (output out.1.2).1
                                                                                  (output out.1.2).2 =
                                                                                true) ∧
                                                                          ¬Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk
                                                                              P3.GoldilocksExt3.starkModel sys T
                                                                              P3.Goldilocks.toZMod P.bounds
                                                                              (Exec.Stark.SAttemptPrunedZk.preamble
                                                                                (P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                                  (output out.1.2).1
                                                                                  (output out.1.2).2)))
                                                                      (P3.ByteLink.byteExperiment verifyM
                                                                        (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T
                                                                          adv)
                                                                        fun p =>
                                                                        (p.1,
                                                                          P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                            (output p.2).1 (output p.2).2))
                                                                      [] ≤
                                                                    ↑(5 * (NT + Q + (NT + N)) + SQ) *
                                                                          (3 / 4 / 2 ^ 128) +
                                                                        3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                          2 ^ 257 +
                                                                      P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_preset_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_preset_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_base_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    P.fri = FriParams.ultraCompact400KBZk →
                      k.key.params.logBlowup = 4 →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 *
                                            (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          ∀ (s₀ : P3.Digest),
                                            P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                              (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                  (claimsBytes compactBytes : ByteArray),
                                                  P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                                                    P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                      compactBytes) ∧
                                                have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                have NT :=
                                                  Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                                have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                ∃ verifyM,
                                                  P3.ByteLink.ComputesByteVerifier
                                                      (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                      (NT + N) verifyM ∧
                                                    ∀ (A : Type)
                                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                      (Q : ℕ),
                                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                        ∀ (output : A → ByteArray × ByteArray),
                                                          Oracle.OracleComp.prob
                                                              (fun out l =>
                                                                (∃ G,
                                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                        List.dlookup x l = some y → G x = y) ∧
                                                                      P.verifyCompactZkBytesOf G
                                                                          (P3.Wire.encodeZkKey
                                                                            (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                          (output out.1.2).1 (output out.1.2).2 =
                                                                        true) ∧
                                                                  ¬Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk
                                                                      P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                      (Exec.Stark.SAttemptPrunedZk.preamble
                                                                        (P3.CompactZkTransfer.compactZkSingleOf
                                                                          (P3.KeygenZk.zkKeyWith k default).compactShape
                                                                          (output out.1.2).1 (output out.1.2).2)))
                                                              (P3.ByteLink.byteExperiment verifyM
                                                                (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                                fun p =>
                                                                (p.1,
                                                                  P3.CompactZkTransfer.compactZkSingleOf
                                                                    (P3.KeygenZk.zkKeyWith k default).compactShape
                                                                    (output p.2).1 (output p.2).2))
                                                              [] ≤
                                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                  2 ^ 257 +
                                                              P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_base_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_int_base_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    P.fri = FriParams.ultraCompact400KBZk →
                      k.key.params.logBlowup = 4 →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 *
                                            (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                            P.statementChecks = true →
                                              ∀ (s₀ : P3.Digest),
                                                P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                      (claimsBytes compactBytes : ByteArray),
                                                      P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                                                        P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                          compactBytes) ∧
                                                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                    have NT :=
                                                      Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                                    have SQ :=
                                                      Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                    ∃ verifyM,
                                                      P3.ByteLink.ComputesByteVerifier
                                                          (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                          (NT + N) verifyM ∧
                                                        ∀ (A : Type)
                                                          (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                          (Q : ℕ),
                                                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                            ∀ (output : A → ByteArray × ByteArray),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    (∃ G,
                                                                        (∀ (x : P3.DomainSep.KeyedInput)
                                                                            (y : P3.Digest),
                                                                            List.dlookup x l = some y → G x = y) ∧
                                                                          P.verifyCompactZkBytesOf G
                                                                              (P3.Wire.encodeZkKey
                                                                                (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                              (output out.1.2).1 (output out.1.2).2 =
                                                                            true) ∧
                                                                      ¬Exec.Stark.OneShardStatementHoldsIntFixedBaseZk
                                                                          P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                          (Exec.Stark.SAttemptPrunedZk.preamble
                                                                            (P3.CompactZkTransfer.compactZkSingleOf
                                                                              (P3.KeygenZk.zkKeyWith k
                                                                                  default).compactShape
                                                                              (output out.1.2).1 (output out.1.2).2)))
                                                                  (P3.ByteLink.byteExperiment verifyM
                                                                    (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                                    fun p =>
                                                                    (p.1,
                                                                      P3.CompactZkTransfer.compactZkSingleOf
                                                                        (P3.KeygenZk.zkKeyWith k default).compactShape
                                                                        (output p.2).1 (output p.2).2))
                                                                  [] ≤
                                                                ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                    3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                      2 ^ 257 +
                                                                  P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_int_base_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_int_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    P.fri = FriParams.ultraCompact400KBZk →
                      k.key.params.logBlowup = 4 →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 *
                                            (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                            P.statementChecks = true →
                                              Stark.Admissible.constraintsPlainOk sys = true →
                                                ∀ (s₀ : P3.Digest),
                                                  P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                        (claimsBytes compactBytes : ByteArray),
                                                        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                                                          P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                            compactBytes) ∧
                                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                      have NT :=
                                                        Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys
                                                          T;
                                                      have SQ :=
                                                        Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                      ∃ verifyM,
                                                        P3.ByteLink.ComputesByteVerifier
                                                            (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                            (NT + N) verifyM ∧
                                                          ∀ (A : Type)
                                                            (adv :
                                                              ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                            (Q : ℕ),
                                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                              ∀ (output : A → ByteArray × ByteArray),
                                                                Oracle.OracleComp.prob
                                                                    (fun out l =>
                                                                      (∃ G,
                                                                          (∀ (x : P3.DomainSep.KeyedInput)
                                                                              (y : P3.Digest),
                                                                              List.dlookup x l = some y → G x = y) ∧
                                                                            P.verifyCompactZkBytesOf G
                                                                                (P3.Wire.encodeZkKey
                                                                                  (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                                (output out.1.2).1 (output out.1.2).2 =
                                                                              true) ∧
                                                                        ¬Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk
                                                                            P3.GoldilocksExt3.starkModel sys T
                                                                            P3.Goldilocks.toZMod P.bounds
                                                                            (Exec.Stark.SAttemptPrunedZk.preamble
                                                                              (P3.CompactZkTransfer.compactZkSingleOf
                                                                                (P3.KeygenZk.zkKeyWith k
                                                                                    default).compactShape
                                                                                (output out.1.2).1 (output out.1.2).2)))
                                                                    (P3.ByteLink.byteExperiment verifyM
                                                                      (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T
                                                                        adv)
                                                                      fun p =>
                                                                      (p.1,
                                                                        P3.CompactZkTransfer.compactZkSingleOf
                                                                          (P3.KeygenZk.zkKeyWith k default).compactShape
                                                                          (output p.2).1 (output p.2).2))
                                                                    [] ≤
                                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                      3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                        2 ^ 257 +
                                                                    P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    ∀ (pr : P3.GoldilocksExt3.ZkPreset),
                      P.fri = pr.fri →
                        k.key.params.logBlowup = pr.fri.logBlowup →
                          0 < sys.fri.maxLogArity →
                            (∀ c ∈ sys.circuits, c.LookupsPlain) →
                              sys.FixedOk →
                                sys.HeightOk →
                                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                    4 * 2 ^ 128 * (pr.L * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L *
                                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 * (pr.L * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          4 * 2 ^ 128 *
                                                (pr.L * Exec.Stark.zetaBoundZkMasked sys +
                                                  Exec.Stark.cosetBoundZk sys) ≤
                                              3 * P3.Goldilocks.order ^ 3 →
                                            ∀ (s₀ : P3.Digest),
                                              P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                    (claimsBytes compactBytes : ByteArray),
                                                    P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                                                      P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                        compactBytes) ∧
                                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                  have NT :=
                                                    Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                                  have SQ :=
                                                    Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                  ∃ verifyM,
                                                    P3.ByteLink.ComputesByteVerifier
                                                        (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                        (NT + N) verifyM ∧
                                                      ∀ (A : Type)
                                                        (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                        (Q : ℕ),
                                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                          ∀ (output : A → ByteArray × ByteArray),
                                                            Oracle.OracleComp.prob
                                                                (fun out l =>
                                                                  (∃ G,
                                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                          List.dlookup x l = some y → G x = y) ∧
                                                                        P.verifyCompactZkBytesOf G
                                                                            (P3.Wire.encodeZkKey
                                                                              (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                            (output out.1.2).1 (output out.1.2).2 =
                                                                          true) ∧
                                                                    ¬Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk
                                                                        P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                        (Exec.Stark.SAttemptPrunedZk.preamble
                                                                          (P3.CompactZkTransfer.compactZkSingleOf
                                                                            (P3.KeygenZk.zkKeyWith k
                                                                                default).compactShape
                                                                            (output out.1.2).1 (output out.1.2).2)))
                                                                (P3.ByteLink.byteExperiment verifyM
                                                                  (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                                  fun p =>
                                                                  (p.1,
                                                                    P3.CompactZkTransfer.compactZkSingleOf
                                                                      (P3.KeygenZk.zkKeyWith k default).compactShape
                                                                      (output p.2).1 (output p.2).2))
                                                                [] ≤
                                                              ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                  3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                    2 ^ 257 +
                                                                P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    ∀ (pr : P3.GoldilocksExt3.ZkPreset),
                      P.fri = pr.fri →
                        k.key.params.logBlowup = pr.fri.logBlowup →
                          0 < sys.fri.maxLogArity →
                            (∀ c ∈ sys.circuits, c.LookupsPlain) →
                              sys.FixedOk →
                                sys.HeightOk →
                                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                    4 * 2 ^ 128 * (pr.L * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L *
                                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 * (pr.L * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          4 * 2 ^ 128 *
                                                (pr.L * Exec.Stark.zetaBoundZkMasked sys +
                                                  Exec.Stark.cosetBoundZk sys) ≤
                                              3 * P3.Goldilocks.order ^ 3 →
                                            Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                              P.statementChecks = true →
                                                ∀ (s₀ : P3.Digest),
                                                  P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                        (claimsBytes compactBytes : ByteArray),
                                                        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                                                          P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                            compactBytes) ∧
                                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                      have NT :=
                                                        Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys
                                                          T;
                                                      have SQ :=
                                                        Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                      ∃ verifyM,
                                                        P3.ByteLink.ComputesByteVerifier
                                                            (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                            (NT + N) verifyM ∧
                                                          ∀ (A : Type)
                                                            (adv :
                                                              ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                            (Q : ℕ),
                                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                              ∀ (output : A → ByteArray × ByteArray),
                                                                Oracle.OracleComp.prob
                                                                    (fun out l =>
                                                                      (∃ G,
                                                                          (∀ (x : P3.DomainSep.KeyedInput)
                                                                              (y : P3.Digest),
                                                                              List.dlookup x l = some y → G x = y) ∧
                                                                            P.verifyCompactZkBytesOf G
                                                                                (P3.Wire.encodeZkKey
                                                                                  (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                                (output out.1.2).1 (output out.1.2).2 =
                                                                              true) ∧
                                                                        ¬Exec.Stark.OneShardStatementHoldsIntFixedBaseZk
                                                                            P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                            (Exec.Stark.SAttemptPrunedZk.preamble
                                                                              (P3.CompactZkTransfer.compactZkSingleOf
                                                                                (P3.KeygenZk.zkKeyWith k
                                                                                    default).compactShape
                                                                                (output out.1.2).1 (output out.1.2).2)))
                                                                    (P3.ByteLink.byteExperiment verifyM
                                                                      (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T
                                                                        adv)
                                                                      fun p =>
                                                                      (p.1,
                                                                        P3.CompactZkTransfer.compactZkSingleOf
                                                                          (P3.KeygenZk.zkKeyWith k default).compactShape
                                                                          (output p.2).1 (output p.2).2))
                                                                    [] ≤
                                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                      3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                        2 ^ 257 +
                                                                    P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    ∀ (pr : P3.GoldilocksExt3.ZkPreset),
                      P.fri = pr.fri →
                        k.key.params.logBlowup = pr.fri.logBlowup →
                          0 < sys.fri.maxLogArity →
                            (∀ c ∈ sys.circuits, c.LookupsPlain) →
                              sys.FixedOk →
                                sys.HeightOk →
                                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                    4 * 2 ^ 128 * (pr.L * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L *
                                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 * (pr.L * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          4 * 2 ^ 128 *
                                                (pr.L * Exec.Stark.zetaBoundZkMasked sys +
                                                  Exec.Stark.cosetBoundZk sys) ≤
                                              3 * P3.Goldilocks.order ^ 3 →
                                            Stark.Admissible.constraintsPlainOk sys = true →
                                              ∀ (s₀ : P3.Digest),
                                                P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                      (claimsBytes compactBytes : ByteArray),
                                                      P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                                                        P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                          compactBytes) ∧
                                                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                    have NT :=
                                                      Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                                    have SQ :=
                                                      Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                    ∃ verifyM,
                                                      P3.ByteLink.ComputesByteVerifier
                                                          (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                          (NT + N) verifyM ∧
                                                        ∀ (A : Type)
                                                          (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                          (Q : ℕ),
                                                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                            ∀ (output : A → ByteArray × ByteArray),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    (∃ G,
                                                                        (∀ (x : P3.DomainSep.KeyedInput)
                                                                            (y : P3.Digest),
                                                                            List.dlookup x l = some y → G x = y) ∧
                                                                          P.verifyCompactZkBytesOf G
                                                                              (P3.Wire.encodeZkKey
                                                                                (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                              (output out.1.2).1 (output out.1.2).2 =
                                                                            true) ∧
                                                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk
                                                                          P3.GoldilocksExt3.starkModel sys T
                                                                          P3.Goldilocks.toZMod P.bounds
                                                                          (Exec.Stark.SAttemptPrunedZk.preamble
                                                                            (P3.CompactZkTransfer.compactZkSingleOf
                                                                              (P3.KeygenZk.zkKeyWith k
                                                                                  default).compactShape
                                                                              (output out.1.2).1 (output out.1.2).2)))
                                                                  (P3.ByteLink.byteExperiment verifyM
                                                                    (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                                    fun p =>
                                                                    (p.1,
                                                                      P3.CompactZkTransfer.compactZkSingleOf
                                                                        (P3.KeygenZk.zkKeyWith k default).compactShape
                                                                        (output p.2).1 (output p.2).2))
                                                                  [] ≤
                                                                ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                    3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                      2 ^ 257 +
                                                                  P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    ∀ (pr : P3.GoldilocksExt3.ZkPreset),
                      P.fri = pr.fri →
                        k.key.params.logBlowup = pr.fri.logBlowup →
                          0 < sys.fri.maxLogArity →
                            (∀ c ∈ sys.circuits, c.LookupsPlain) →
                              sys.FixedOk →
                                sys.HeightOk →
                                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                    4 * 2 ^ 128 * (pr.L * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L *
                                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 * (pr.L * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          4 * 2 ^ 128 *
                                                (pr.L * Exec.Stark.zetaBoundZkMasked sys +
                                                  Exec.Stark.cosetBoundZk sys) ≤
                                              3 * P3.Goldilocks.order ^ 3 →
                                            Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                              P.statementChecks = true →
                                                Stark.Admissible.constraintsPlainOk sys = true →
                                                  ∀ (s₀ : P3.Digest),
                                                    P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
                                                      (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                          (claimsBytes compactBytes : ByteArray),
                                                          P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                                                            P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k)
                                                              claimsBytes compactBytes) ∧
                                                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                        have NT :=
                                                          Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys
                                                            T;
                                                        have SQ :=
                                                          Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                        ∃ verifyM,
                                                          P3.ByteLink.ComputesByteVerifier
                                                              (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys
                                                                T)
                                                              (NT + N) verifyM ∧
                                                            ∀ (A : Type)
                                                              (adv :
                                                                ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                              (Q : ℕ),
                                                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                                ∀ (output : A → ByteArray × ByteArray),
                                                                  Oracle.OracleComp.prob
                                                                      (fun out l =>
                                                                        (∃ G,
                                                                            (∀ (x : P3.DomainSep.KeyedInput)
                                                                                (y : P3.Digest),
                                                                                List.dlookup x l = some y → G x = y) ∧
                                                                              P.verifyCompactZkBytesOf G
                                                                                  (P3.Wire.encodeZkKey
                                                                                    (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                                  (output out.1.2).1
                                                                                  (output out.1.2).2 =
                                                                                true) ∧
                                                                          ¬Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk
                                                                              P3.GoldilocksExt3.starkModel sys T
                                                                              P3.Goldilocks.toZMod P.bounds
                                                                              (Exec.Stark.SAttemptPrunedZk.preamble
                                                                                (P3.CompactZkTransfer.compactZkSingleOf
                                                                                  (P3.KeygenZk.zkKeyWith k
                                                                                      default).compactShape
                                                                                  (output out.1.2).1
                                                                                  (output out.1.2).2)))
                                                                      (P3.ByteLink.byteExperiment verifyM
                                                                        (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T
                                                                          adv)
                                                                        fun p =>
                                                                        (p.1,
                                                                          P3.CompactZkTransfer.compactZkSingleOf
                                                                            (P3.KeygenZk.zkKeyWith k
                                                                                default).compactShape
                                                                            (output p.2).1 (output p.2).2))
                                                                      [] ≤
                                                                    ↑(5 * (NT + Q + (NT + N)) + SQ) *
                                                                          (3 / 4 / 2 ^ 128) +
                                                                        3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                          2 ^ 257 +
                                                                      P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq

/--
info: structure Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps (P : Stark.Profile) (pre : Stark.HidingPreset)
  (vkBytes : ByteArray) (k : P3.Wire.ZkKey) (sys : Stark.System P3.Goldilocks P3.Digest)
  (T : Exec.Stark.FixedTrace P3.Goldilocks) (balance plain : Bool) : Prop
number of parameters: 8
fields:
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hdec : P3.Wire.decodeZkKey vkBytes = some k
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hw : k.key.wireOk = true
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hrw : k.randomizerWidth < 65536
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hml : k.minLogDegree < 65536
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hck : k.check = true
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hks : k.toSystem = some sys
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hT : Exec.Stark.fixedTraceOkZk sys T = true
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hroot : k.key.preprocessedCommit =
      some #[P3.KeygenZk.fixedRootZk sys T]
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hfix1 : ((List.range sys.circuits.size).any fun ci =>
        (sys.preprocessedIndices.getD ci none).isSome) =
      true
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hfriP : P.fri = pre.fri
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hlb : k.key.params.logBlowup = pre.fri.logBlowup
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hcap : 0 < sys.fri.maxLogArity
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hplain : ∀ c ∈ sys.circuits, c.LookupsPlain
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hfixed : sys.FixedOk
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hheightOk : sys.HeightOk
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hNp : Stark.Admissible.boundsMax sys P.bounds <
      P3.Goldilocks.order
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hB : 4 * 2 ^ 128 *
        (pre.listBound * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
      3 * P3.Goldilocks.order ^ 3
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hG : 4 * 2 ^ 128 *
        (pre.listBound * (2 * Exec.Stark.itemBound sys P.bounds.toBounds * Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
      3 * P3.Goldilocks.order ^ 3
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hC : 4 * 2 ^ 128 *
        (pre.listBound * (Exec.Stark.constraintBound sys 3 - 1)) ≤
      3 * P3.Goldilocks.order ^ 3
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hZ : 4 * 2 ^ 128 *
        (pre.listBound * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
      3 * P3.Goldilocks.order ^ 3
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hkey : balance = true →
      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hstmt : balance = true → P.statementChecks = true
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.hplainC : plain = true →
      Stark.Admissible.constraintsPlainOk sys = true
constructor:
  Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps.mk {P : Stark.Profile} {pre : Stark.HidingPreset}
    {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
    {T : Exec.Stark.FixedTrace P3.Goldilocks} {balance plain : Bool} (hdec : P3.Wire.decodeZkKey vkBytes = some k)
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : Exec.Stark.fixedTraceOkZk sys T = true)
    (hroot : k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T])
    (hfix1 : ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true)
    (hfriP : P.fri = pre.fri) (hlb : k.key.params.logBlowup = pre.fri.logBlowup) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hNp : Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order)
    (hB :
      4 * 2 ^ 128 * (pre.listBound * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤ 3 * P3.Goldilocks.order ^ 3)
    (hG :
      4 * 2 ^ 128 *
          (pre.listBound *
            (2 * Exec.Stark.itemBound sys P.bounds.toBounds * Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
        3 * P3.Goldilocks.order ^ 3)
    (hC : 4 * 2 ^ 128 * (pre.listBound * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3)
    (hZ :
      4 * 2 ^ 128 * (pre.listBound * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
        3 * P3.Goldilocks.order ^ 3)
    (hkey : balance = true → Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true)
    (hstmt : balance = true → P.statementChecks = true)
    (hplainC : plain = true → Stark.Admissible.constraintsPlainOk sys = true) :
    P3.ZkKeyChecksSound.ZkImportedHyps P pre vkBytes k sys T balance plain
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.ZkImportedHyps

/--
info: @P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound : ∀ {P : Stark.Profile} {pre : Stark.HidingPreset}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.zkKeyChecksSingleImported pre vkBytes T balance plain = true →
    ∃ k sys, P3.ZkKeyChecksSound.ZkImportedHyps P pre vkBytes k sys T balance plain
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound

/--
info: @P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq_checked : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.zkKeyChecksSingleImported Stark.HidingPreset.ultra vkBytes T balance plain = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes proofBytes : ByteArray),
                P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                  P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes proofBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
              have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T) (NT + N)
                    verifyM ∧
                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                      ∀ (output : A → ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey (P3.KeygenZk.zkKeyWith k out.1.1))
                                        (output out.1.2).1 (output out.1.2).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk P3.GoldilocksExt3.starkModel sys
                                    T P.bounds
                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                      (P3.VerifyBytesZkSingleSound.zkSingleOf (output out.1.2).1 (output out.1.2).2)))
                            (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                              fun p => (p.1, P3.VerifyBytesZkSingleSound.zkSingleOf (output p.2).1 (output p.2).2))
                            [] ≤
                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq_checked

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_field_base_sq_checked

/--
info: @P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq_checked : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks} {plain : Bool},
  P.zkKeyChecksSingleImported Stark.HidingPreset.ultra vkBytes T true plain = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes proofBytes : ByteArray),
                P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                  P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes proofBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
              have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T) (NT + N)
                    verifyM ∧
                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                      ∀ (output : A → ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey (P3.KeygenZk.zkKeyWith k out.1.1))
                                        (output out.1.2).1 (output out.1.2).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsIntFixedBaseZk P3.GoldilocksExt3.starkModel sys T
                                    P.bounds
                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                      (P3.VerifyBytesZkSingleSound.zkSingleOf (output out.1.2).1 (output out.1.2).2)))
                            (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                              fun p => (p.1, P3.VerifyBytesZkSingleSound.zkSingleOf (output p.2).1 (output p.2).2))
                            [] ≤
                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq_checked

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_int_base_sq_checked

/--
info: @P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq_checked : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks} {balance : Bool},
  P.zkKeyChecksSingleImported Stark.HidingPreset.ultra vkBytes T balance true = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes proofBytes : ByteArray),
                P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                  P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes proofBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
              have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T) (NT + N)
                    verifyM ∧
                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                      ∀ (output : A → ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey (P3.KeygenZk.zkKeyWith k out.1.1))
                                        (output out.1.2).1 (output out.1.2).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk P3.GoldilocksExt3.starkModel sys
                                    T P3.Goldilocks.toZMod P.bounds
                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                      (P3.VerifyBytesZkSingleSound.zkSingleOf (output out.1.2).1 (output out.1.2).2)))
                            (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                              fun p => (p.1, P3.VerifyBytesZkSingleSound.zkSingleOf (output p.2).1 (output p.2).2))
                            [] ≤
                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq_checked

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_sq_checked

/--
info: @P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq_checked : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.zkKeyChecksSingleImported Stark.HidingPreset.ultra vkBytes T true true = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes proofBytes : ByteArray),
                P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                  P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes proofBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
              have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T) (NT + N)
                    verifyM ∧
                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                      ∀ (output : A → ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey (P3.KeygenZk.zkKeyWith k out.1.1))
                                        (output out.1.2).1 (output out.1.2).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk P3.GoldilocksExt3.starkModel sys T
                                    P3.Goldilocks.toZMod P.bounds
                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                      (P3.VerifyBytesZkSingleSound.zkSingleOf (output out.1.2).1 (output out.1.2).2)))
                            (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                              fun p => (p.1, P3.VerifyBytesZkSingleSound.zkSingleOf (output p.2).1 (output p.2).2))
                            [] ≤
                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq_checked

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_sq_checked

/--
info: @P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_field_base_preset_sq_checked : ∀ {P : Stark.Profile}
  (pre : Stark.HidingPreset) {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.zkKeyChecksSingleImported pre vkBytes T balance plain = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes proofBytes : ByteArray),
                P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                  P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes proofBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
              have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T) (NT + N)
                    verifyM ∧
                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                      ∀ (output : A → ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey (P3.KeygenZk.zkKeyWith k out.1.1))
                                        (output out.1.2).1 (output out.1.2).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk P3.GoldilocksExt3.starkModel sys
                                    T P.bounds
                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                      (P3.VerifyBytesZkSingleSound.zkSingleOf (output out.1.2).1 (output out.1.2).2)))
                            (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                              fun p => (p.1, P3.VerifyBytesZkSingleSound.zkSingleOf (output p.2).1 (output p.2).2))
                            [] ≤
                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_field_base_preset_sq_checked

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_field_base_preset_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_field_base_preset_sq_checked

/--
info: @P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_preset_sq_checked : ∀
  {P : Stark.Profile} (pre : Stark.HidingPreset) {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks}
  {balance : Bool},
  P.zkKeyChecksSingleImported pre vkBytes T balance true = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes proofBytes : ByteArray),
                P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                  P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes proofBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
              have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T) (NT + N)
                    verifyM ∧
                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                      ∀ (output : A → ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey (P3.KeygenZk.zkKeyWith k out.1.1))
                                        (output out.1.2).1 (output out.1.2).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk P3.GoldilocksExt3.starkModel sys
                                    T P3.Goldilocks.toZMod P.bounds
                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                      (P3.VerifyBytesZkSingleSound.zkSingleOf (output out.1.2).1 (output out.1.2).2)))
                            (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                              fun p => (p.1, P3.VerifyBytesZkSingleSound.zkSingleOf (output p.2).1 (output p.2).2))
                            [] ≤
                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_preset_sq_checked

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_preset_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_base_preset_sq_checked

/--
info: @P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_preset_sq_checked : ∀
  {P : Stark.Profile} (pre : Stark.HidingPreset) {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.zkKeyChecksSingleImported pre vkBytes T true true = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes proofBytes : ByteArray),
                P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
                  P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey k) claimsBytes proofBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
              have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T) (NT + N)
                    verifyM ∧
                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                      ∀ (output : A → ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesZkSingleOf G (P3.Wire.encodeZkKey (P3.KeygenZk.zkKeyWith k out.1.1))
                                        (output out.1.2).1 (output out.1.2).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk P3.GoldilocksExt3.starkModel sys T
                                    P3.Goldilocks.toZMod P.bounds
                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                      (P3.VerifyBytesZkSingleSound.zkSingleOf (output out.1.2).1 (output out.1.2).2)))
                            (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                              fun p => (p.1, P3.VerifyBytesZkSingleSound.zkSingleOf (output p.2).1 (output p.2).2))
                            [] ≤
                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_preset_sq_checked

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_preset_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyBytesZkSingle_soundness_v6zk_imported_plain_int_base_preset_sq_checked

/--
info: Stark.Profile.zkKeyChecksSingleImported : Stark.Profile →
  Stark.HidingPreset → ByteArray → P3.FixedKeygen.FixedTrace P3.Goldilocks → Bool → Bool → Bool
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Profile.zkKeyChecksSingleImported

/--
info: 'Cryptix.CertiFRI.Stark.Profile.zkKeyChecksSingleImported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Profile.zkKeyChecksSingleImported

/--
info: Stark.ZkKeyChecks.keyOk : P3.Wire.ZkKey →
  Stark.System P3.Goldilocks P3.Digest → P3.FixedKeygen.FixedTrace P3.Goldilocks → Bool
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.ZkKeyChecks.keyOk

/--
info: 'Cryptix.CertiFRI.Stark.ZkKeyChecks.keyOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.ZkKeyChecks.keyOk

/--
info: Stark.ZkKeyChecks.sysOk : Stark.Profile →
  Stark.HidingPreset → P3.Wire.ZkKey → Stark.System P3.Goldilocks P3.Digest → Bool → Bool → Bool
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.ZkKeyChecks.sysOk

/--
info: 'Cryptix.CertiFRI.Stark.ZkKeyChecks.sysOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.ZkKeyChecks.sysOk

/--
info: Stark.HidingPreset.zk : Stark.HidingPreset → P3.GoldilocksExt3.ZkPreset
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.HidingPreset.zk

/--
info: 'Cryptix.CertiFRI.Stark.HidingPreset.zk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.HidingPreset.zk

end Cryptix.CertiFRI.Audit128
