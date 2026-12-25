import CryptixProofs.CertiFRI.P3.ZkKeyChecksCompact

/-!
# Axiom pins and statement locks of the checked compact hiding theorems

Pins the axioms (`#print axioms`) and locks the statements (`#check @`) of the imported-key
theorems of the compact hiding verifier restated over the checker of imported hiding keys
(`P3/ZkKeyChecksCompact.lean`). Written by `scripts/gen-locks.sh --axioms`.
-/

namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: @P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq_checked : ∀ {P : Stark.Profile}
  (pre : Stark.HidingPreset) {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.zkKeyChecksSingleImported pre vkBytes T balance plain = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                  P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes compactBytes) ∧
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
                                    P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey (P3.KeygenZk.zkKeyWith k out.1.1))
                                        (output out.1.2).1 (output out.1.2).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk P3.GoldilocksExt3.starkModel sys
                                    T P.bounds
                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                      (P3.CompactZkTransfer.compactZkSingleOf
                                        (P3.KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1
                                        (output out.1.2).2)))
                            (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                              fun p =>
                              (p.1,
                                P3.CompactZkTransfer.compactZkSingleOf (P3.KeygenZk.zkKeyWith k default).compactShape
                                  (output p.2).1 (output p.2).2))
                            [] ≤
                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq_checked

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq_checked

/--
info: @P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq_checked : ∀ {P : Stark.Profile}
  (pre : Stark.HidingPreset) {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks} {plain : Bool},
  P.zkKeyChecksSingleImported pre vkBytes T true plain = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                  P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes compactBytes) ∧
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
                                    P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey (P3.KeygenZk.zkKeyWith k out.1.1))
                                        (output out.1.2).1 (output out.1.2).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsIntFixedBaseZk P3.GoldilocksExt3.starkModel sys T
                                    P.bounds
                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                      (P3.CompactZkTransfer.compactZkSingleOf
                                        (P3.KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1
                                        (output out.1.2).2)))
                            (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                              fun p =>
                              (p.1,
                                P3.CompactZkTransfer.compactZkSingleOf (P3.KeygenZk.zkKeyWith k default).compactShape
                                  (output p.2).1 (output p.2).2))
                            [] ≤
                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq_checked

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq_checked

/--
info: @P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked : ∀
  {P : Stark.Profile} (pre : Stark.HidingPreset) {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks}
  {balance : Bool},
  P.zkKeyChecksSingleImported pre vkBytes T balance true = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                  P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes compactBytes) ∧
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
                                    P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey (P3.KeygenZk.zkKeyWith k out.1.1))
                                        (output out.1.2).1 (output out.1.2).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk P3.GoldilocksExt3.starkModel sys
                                    T P3.Goldilocks.toZMod P.bounds
                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                      (P3.CompactZkTransfer.compactZkSingleOf
                                        (P3.KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1
                                        (output out.1.2).2)))
                            (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                              fun p =>
                              (p.1,
                                P3.CompactZkTransfer.compactZkSingleOf (P3.KeygenZk.zkKeyWith k default).compactShape
                                  (output p.2).1 (output p.2).2))
                            [] ≤
                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked

/--
info: @P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq_checked : ∀
  {P : Stark.Profile} (pre : Stark.HidingPreset) {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.zkKeyChecksSingleImported pre vkBytes T true true = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.VerifyBytesZkSingleImported.ImportedKeyFactsZk k sys T ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                  P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes compactBytes) ∧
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
                                    P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey (P3.KeygenZk.zkKeyWith k out.1.1))
                                        (output out.1.2).1 (output out.1.2).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk P3.GoldilocksExt3.starkModel sys T
                                    P3.Goldilocks.toZMod P.bounds
                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                      (P3.CompactZkTransfer.compactZkSingleOf
                                        (P3.KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1
                                        (output out.1.2).2)))
                            (P3.ByteLink.byteExperiment verifyM (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                              fun p =>
                              (p.1,
                                P3.CompactZkTransfer.compactZkSingleOf (P3.KeygenZk.zkKeyWith k default).compactShape
                                  (output p.2).1 (output p.2).2))
                            [] ≤
                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq_checked

/--
info: 'Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq_checked

end Cryptix.CertiFRI.Audit128
