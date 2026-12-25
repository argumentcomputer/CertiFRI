import CryptixProofs.CertiFRI.P3.KeyChecksProfile

/-!
# Axiom pins and statement locks for the profile checks of the key checkers

Pins, with `#guard_msgs` on `#print axioms`, the axioms of the theorems of
`P3/KeyChecksProfile.lean`, and locks, with `#guard_msgs` on `#check @` (and `#print` for the
flag and parameter checks `KeyChecks.pinnedGateOk`, `KeyChecks.oneShardGateOk` and
`ZkKeyChecks.gateOk`), their full statements:

* `*_profile`: a key that passes a checker for a profile at a preset has the profile's FRI
  parameters, the pinning flag of its verifier and a cap of one root, and the profile has the
  preset's parameters and the verifier's hiding and pinning flags; a hiding key also has the least
  log trace height its parameters determine;
* `verifyBytesPinnedWith_of_*`, `verifyBytes_of_*`, `verifyBytesZkSingleOf_of_*`: a key that passes
  a checker gives a system on which the verifier is its checks of the proof, so the verifier never
  rejects for a parameter or flag of the profile (`Profile.verifyBytesPinned_eq_with` gives
  `verifyBytesPinned` as `verifyBytesPinnedWith quotientLog`).
-/

namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: Stark.KeyChecks.pinnedGateOk : Stark.Profile → Stark.System P3.Goldilocks P3.Digest → Bool
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk

/--
info: 'Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk

/--
info: Stark.KeyChecks.oneShardGateOk : Stark.Profile → Stark.System P3.Goldilocks P3.Digest → Bool
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.KeyChecks.oneShardGateOk

/--
info: 'Cryptix.CertiFRI.Stark.KeyChecks.oneShardGateOk' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.KeyChecks.oneShardGateOk

/--
info: Stark.ZkKeyChecks.gateOk : Stark.Profile → Stark.System P3.Goldilocks P3.Digest → Bool
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.ZkKeyChecks.gateOk

/--
info: 'Cryptix.CertiFRI.Stark.ZkKeyChecks.gateOk' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.ZkKeyChecks.gateOk

/--
info: @P3.KeyChecksProfile.toPinnedSystem_params : ∀ {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.toPinnedSystem = some sys → k.params.stage1Pinning = true ∧ k.params.capHeight = 0 ∧ sys.fri = k.params.toFriParams
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.toPinnedSystem_params

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.toPinnedSystem_params' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.toPinnedSystem_params

/--
info: @P3.KeyChecksProfile.toSystem_params : ∀ {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.toSystem = some sys → k.params.stage1Pinning = false ∧ k.params.capHeight = 0 ∧ sys.fri = k.params.toFriParams
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.toSystem_params

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.toSystem_params' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.toSystem_params

/--
info: @P3.KeyChecksProfile.zkToSystem_params : ∀ {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.toSystem = some sys →
    k.key.params.stage1Pinning = false ∧ k.key.params.capHeight = 0 ∧ sys.fri = k.key.params.toFriParams
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.zkToSystem_params

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.zkToSystem_params' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.zkToSystem_params

/--
info: @P3.KeyChecksProfile.pinnedGateOk_spec : ∀ {P : Stark.Profile} {sys : Stark.System P3.Goldilocks P3.Digest},
  Stark.KeyChecks.pinnedGateOk P sys = true → P.zk = false ∧ P.stage1Pinning = true ∧ sys.fri = P.fri
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.pinnedGateOk_spec

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.pinnedGateOk_spec' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.pinnedGateOk_spec

/--
info: @P3.KeyChecksProfile.oneShardGateOk_spec : ∀ {P : Stark.Profile} {sys : Stark.System P3.Goldilocks P3.Digest},
  Stark.KeyChecks.oneShardGateOk P sys = true → P.zk = false ∧ P.stage1Pinning = false ∧ sys.fri = P.fri
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.oneShardGateOk_spec

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.oneShardGateOk_spec' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.oneShardGateOk_spec

/--
info: @P3.KeyChecksProfile.zkGateOk_spec : ∀ {P : Stark.Profile} {sys : Stark.System P3.Goldilocks P3.Digest},
  Stark.ZkKeyChecks.gateOk P sys = true → P.zk = true ∧ P.stage1Pinning = false ∧ sys.fri = P.fri
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.zkGateOk_spec

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.zkGateOk_spec' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.zkGateOk_spec

/--
info: @P3.KeyChecksProfile.verifyBytesPinnedWith_of_gate : ∀ {P : Stark.Profile} {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      Stark.KeyChecks.pinnedGateOk P sys = true →
        ∀ (qlog : Stark.Circuit P3.Goldilocks → ℕ) (claimsBytes messagesBytes proofBytes : ByteArray),
          Stark.Profile.verifyBytesPinnedWith qlog P vkBytes claimsBytes messagesBytes proofBytes =
            match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeMessages messagesBytes,
              P3.Wire.decodeBatchPinned proofBytes with
            | some expected, some msgs, some pb =>
              P.pinnedPreambleChecks sys pb.batch &&
                    Stark.Profile.verifyBatchPinnedWith qlog P (P3.v6BatchInit key) sys pb &&
                  P3.carriesStatement pb.batch expected msgs &&
                P.statementAdmitted sys expected msgs
            | x, x_1, x_2 => false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_gate

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_gate

/--
info: @P3.KeyChecksProfile.verifyBytes_of_gate : ∀ {P : Stark.Profile} {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      Stark.KeyChecks.oneShardGateOk P sys = true →
        ∀ (claimsBytes messagesBytes proofBytes : ByteArray),
          P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes =
            match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeMessages messagesBytes,
              P3.Wire.decodeBatch proofBytes with
            | some expected, some msgs, some b =>
              P.preambleChecks sys b && P.verifyBatch (P3.v6BatchInit key) sys b &&
                  P3.carriesStatement b expected msgs &&
                P.statementAdmitted sys expected msgs
            | x, x_1, x_2 => false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_gate

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_gate

/--
info: @P3.KeyChecksProfile.verifyCompactSingleBytes_of_gate : ∀ {P : Stark.Profile} {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      Stark.KeyChecks.oneShardGateOk P sys = true →
        ∀ (claimsBytes compactBytes : ByteArray),
          P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes =
            match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeCompactV6 key.compactShape compactBytes with
            | some claims, some p => P.singleCheck key sys claims p && P.statementAdmitted sys claims #[]
            | x, x_1 => false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.verifyCompactSingleBytes_of_gate

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.verifyCompactSingleBytes_of_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.verifyCompactSingleBytes_of_gate

/--
info: @P3.KeyChecksProfile.verifyBytesZkSingleOf_of_gate : ∀ {P : Stark.Profile} {vkBytes : ByteArray} {key : P3.Wire.ZkKey}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      Stark.ZkKeyChecks.gateOk P sys = true →
        ∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes proofBytes : ByteArray),
          P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
            match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeZkSingle proofBytes with
            | some claims, some p => P.singleCheckZkOf G key sys claims p && P.statementAdmitted sys claims #[]
            | x, x_1 => false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesZkSingleOf_of_gate

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesZkSingleOf_of_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesZkSingleOf_of_gate

/--
info: @P3.KeyChecksProfile.keyChecksPinned_gate : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k₀ : P3.Wire.Key}
  {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksPinned pre k₀ T balance plain = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys ∧
        k₀.wireOk = true ∧
          (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true ∧
            Stark.KeyChecks.pinnedSysOk P pre sys balance plain = true ∧ Stark.KeyChecks.pinnedGateOk P sys = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinned_gate

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinned_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinned_gate

/--
info: @P3.KeyChecksProfile.keyChecksPinnedImported_gate : ∀ {P : Stark.Profile} {pre : Stark.Preset} {vkBytes : ByteArray}
  {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksPinnedImported pre vkBytes T balance plain = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toPinnedSystem = some sys ∧
          Stark.KeyChecks.pinnedSysOk P pre sys balance plain = true ∧ Stark.KeyChecks.pinnedGateOk P sys = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedImported_gate

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedImported_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedImported_gate

/--
info: @P3.KeyChecksProfile.keyChecksPinnedNoFixed_gate : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k : P3.Wire.Key}
  {balance plain : Bool},
  P.keyChecksPinnedNoFixed pre k balance plain = true →
    ∃ sys,
      k.toPinnedSystem = some sys ∧
        k.wireOk = true ∧
          k.check = true ∧
            Stark.KeyChecks.pinnedSysOk P pre sys balance plain = true ∧ Stark.KeyChecks.pinnedGateOk P sys = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedNoFixed_gate

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedNoFixed_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedNoFixed_gate

/--
info: @P3.KeyChecksProfile.keyChecksOneShard_gate : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k₀ : P3.Wire.Key}
  {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksOneShard pre k₀ T balance plain = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys ∧
        k₀.wireOk = true ∧
          (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true ∧
            Stark.KeyChecks.oneShardSysOk P pre sys balance plain = true ∧ Stark.KeyChecks.oneShardGateOk P sys = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShard_gate

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShard_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShard_gate

/--
info: @P3.KeyChecksProfile.keyChecksOneShardImported_gate : ∀ {P : Stark.Profile} {pre : Stark.Preset} {vkBytes : ByteArray}
  {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksOneShardImported pre vkBytes T balance plain = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          Stark.KeyChecks.oneShardSysOk P pre sys balance plain = true ∧ Stark.KeyChecks.oneShardGateOk P sys = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardImported_gate

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardImported_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardImported_gate

/--
info: @P3.KeyChecksProfile.keyChecksOneShardNoFixed_gate : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k : P3.Wire.Key}
  {plain : Bool},
  P.keyChecksOneShardNoFixed pre k plain = true →
    ∃ sys,
      k.toSystem = some sys ∧
        k.wireOk = true ∧
          k.check = true ∧
            Stark.KeyChecks.oneShardSysOk P pre sys false plain = true ∧ Stark.KeyChecks.oneShardGateOk P sys = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardNoFixed_gate

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardNoFixed_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardNoFixed_gate

/--
info: @P3.KeyChecksProfile.zkKeyChecksSingleImported_gate : ∀ {P : Stark.Profile} {pre : Stark.HidingPreset}
  {vkBytes : ByteArray} {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.zkKeyChecksSingleImported pre vkBytes T balance plain = true →
    ∃ k sys,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          Stark.ZkKeyChecks.sysOk P pre k sys balance plain = true ∧ Stark.ZkKeyChecks.gateOk P sys = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.zkKeyChecksSingleImported_gate

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.zkKeyChecksSingleImported_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.zkKeyChecksSingleImported_gate

/--
info: @P3.KeyChecksProfile.keyChecksPinned_profile : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k₀ : P3.Wire.Key}
  {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksPinned pre k₀ T balance plain = true →
    k₀.params.toFriParams = P.fri ∧
      pre.friOk P = true ∧
        k₀.params.stage1Pinning = true ∧ k₀.params.capHeight = 0 ∧ P.zk = false ∧ P.stage1Pinning = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinned_profile

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinned_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinned_profile

/--
info: @P3.KeyChecksProfile.keyChecksPinnedImported_profile : ∀ {P : Stark.Profile} {pre : Stark.Preset} {vkBytes : ByteArray}
  {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksPinnedImported pre vkBytes T balance plain = true →
    ∃ k,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.params.toFriParams = P.fri ∧
          pre.friOk P = true ∧
            k.params.stage1Pinning = true ∧ k.params.capHeight = 0 ∧ P.zk = false ∧ P.stage1Pinning = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedImported_profile

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedImported_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedImported_profile

/--
info: @P3.KeyChecksProfile.keyChecksPinnedNoFixed_profile : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k : P3.Wire.Key}
  {balance plain : Bool},
  P.keyChecksPinnedNoFixed pre k balance plain = true →
    k.params.toFriParams = P.fri ∧
      pre.friOk P = true ∧
        k.params.stage1Pinning = true ∧ k.params.capHeight = 0 ∧ P.zk = false ∧ P.stage1Pinning = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedNoFixed_profile

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedNoFixed_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksPinnedNoFixed_profile

/--
info: @P3.KeyChecksProfile.keyChecksOneShard_profile : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k₀ : P3.Wire.Key}
  {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksOneShard pre k₀ T balance plain = true →
    k₀.params.toFriParams = P.fri ∧
      pre.friOk P = true ∧
        k₀.params.stage1Pinning = false ∧ k₀.params.capHeight = 0 ∧ P.zk = false ∧ P.stage1Pinning = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShard_profile

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShard_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShard_profile

/--
info: @P3.KeyChecksProfile.keyChecksOneShardImported_profile : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {vkBytes : ByteArray} {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksOneShardImported pre vkBytes T balance plain = true →
    ∃ k,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.params.toFriParams = P.fri ∧
          pre.friOk P = true ∧
            k.params.stage1Pinning = false ∧ k.params.capHeight = 0 ∧ P.zk = false ∧ P.stage1Pinning = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardImported_profile

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardImported_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardImported_profile

/--
info: @P3.KeyChecksProfile.keyChecksOneShardNoFixed_profile : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k : P3.Wire.Key}
  {plain : Bool},
  P.keyChecksOneShardNoFixed pre k plain = true →
    k.params.toFriParams = P.fri ∧
      pre.friOk P = true ∧
        k.params.stage1Pinning = false ∧ k.params.capHeight = 0 ∧ P.zk = false ∧ P.stage1Pinning = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardNoFixed_profile

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardNoFixed_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.keyChecksOneShardNoFixed_profile

/--
info: @P3.KeyChecksProfile.zkKeyChecksSingleImported_profile : ∀ {P : Stark.Profile} {pre : Stark.HidingPreset}
  {vkBytes : ByteArray} {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.zkKeyChecksSingleImported pre vkBytes T balance plain = true →
    ∃ k,
      P3.Wire.decodeZkKey vkBytes = some k ∧
        k.key.params.toFriParams = pre.fri ∧
          P.fri = pre.fri ∧
            k.key.params.stage1Pinning = false ∧
              k.key.params.capHeight = 0 ∧
                k.minLogDegree = Stark.minZkLogDegree pre.fri.numQueries 3 pre.fri.maxLogArity ∧
                  P.zk = true ∧ P.stage1Pinning = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.zkKeyChecksSingleImported_profile

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.zkKeyChecksSingleImported_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.zkKeyChecksSingleImported_profile

/--
info: @P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinned : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {k₀ : P3.Wire.Key} {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksPinned pre k₀ T balance plain = true →
    ∀ (d : P3.Digest),
      ∃ sys,
        P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
            some (P3.ByteLinkPinnedFixed.keyWith k₀ d) ∧
          (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some sys ∧
            ∀ (qlog : Stark.Circuit P3.Goldilocks → ℕ) (claimsBytes messagesBytes proofBytes : ByteArray),
              Stark.Profile.verifyBytesPinnedWith qlog P (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d))
                  claimsBytes messagesBytes proofBytes =
                match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeMessages messagesBytes,
                  P3.Wire.decodeBatchPinned proofBytes with
                | some expected, some msgs, some pb =>
                  P.pinnedPreambleChecks sys pb.batch &&
                        Stark.Profile.verifyBatchPinnedWith qlog P
                          (P3.v6BatchInit (P3.ByteLinkPinnedFixed.keyWith k₀ d)) sys pb &&
                      P3.carriesStatement pb.batch expected msgs &&
                    P.statementAdmitted sys expected msgs
                | x, x_1, x_2 => false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinned

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinned

/--
info: @P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinnedImported : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {vkBytes : ByteArray} {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksPinnedImported pre vkBytes T balance plain = true →
    ∃ key sys,
      P3.Wire.decodeKey vkBytes = some key ∧
        key.toPinnedSystem = some sys ∧
          ∀ (qlog : Stark.Circuit P3.Goldilocks → ℕ) (claimsBytes messagesBytes proofBytes : ByteArray),
            Stark.Profile.verifyBytesPinnedWith qlog P vkBytes claimsBytes messagesBytes proofBytes =
              match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeMessages messagesBytes,
                P3.Wire.decodeBatchPinned proofBytes with
              | some expected, some msgs, some pb =>
                P.pinnedPreambleChecks sys pb.batch &&
                      Stark.Profile.verifyBatchPinnedWith qlog P (P3.v6BatchInit key) sys pb &&
                    P3.carriesStatement pb.batch expected msgs &&
                  P.statementAdmitted sys expected msgs
              | x, x_1, x_2 => false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinnedImported

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinnedImported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinnedImported

/--
info: @P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinnedNoFixed : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {k : P3.Wire.Key} {balance plain : Bool},
  P.keyChecksPinnedNoFixed pre k balance plain = true →
    ∃ sys,
      P3.Wire.decodeKey (P3.Wire.encodeKey k) = some k ∧
        k.toPinnedSystem = some sys ∧
          ∀ (qlog : Stark.Circuit P3.Goldilocks → ℕ) (claimsBytes messagesBytes proofBytes : ByteArray),
            Stark.Profile.verifyBytesPinnedWith qlog P (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes =
              match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeMessages messagesBytes,
                P3.Wire.decodeBatchPinned proofBytes with
              | some expected, some msgs, some pb =>
                P.pinnedPreambleChecks sys pb.batch &&
                      Stark.Profile.verifyBatchPinnedWith qlog P (P3.v6BatchInit k) sys pb &&
                    P3.carriesStatement pb.batch expected msgs &&
                  P.statementAdmitted sys expected msgs
              | x, x_1, x_2 => false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinnedNoFixed

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinnedNoFixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesPinnedWith_of_keyChecksPinnedNoFixed

/--
info: @P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShard : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k₀ : P3.Wire.Key}
  {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksOneShard pre k₀ T balance plain = true →
    ∀ (d : P3.Digest),
      ∃ sys,
        P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
            some (P3.ByteLinkPinnedFixed.keyWith k₀ d) ∧
          (P3.ByteLinkPinnedFixed.keyWith k₀ d).toSystem = some sys ∧
            (∀ (claimsBytes messagesBytes proofBytes : ByteArray),
                P.verifyBytes (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes messagesBytes
                    proofBytes =
                  match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeMessages messagesBytes,
                    P3.Wire.decodeBatch proofBytes with
                  | some expected, some msgs, some b =>
                    P.preambleChecks sys b &&
                          P.verifyBatch (P3.v6BatchInit (P3.ByteLinkPinnedFixed.keyWith k₀ d)) sys b &&
                        P3.carriesStatement b expected msgs &&
                      P.statementAdmitted sys expected msgs
                  | x, x_1, x_2 => false) ∧
              ∀ (claimsBytes compactBytes : ByteArray),
                P.verifyCompactSingleBytes (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes
                    compactBytes =
                  match P3.Wire.decodeClaims claimsBytes,
                    P3.Wire.decodeCompactV6 (P3.ByteLinkPinnedFixed.keyWith k₀ d).compactShape compactBytes with
                  | some claims, some p =>
                    P.singleCheck (P3.ByteLinkPinnedFixed.keyWith k₀ d) sys claims p &&
                      P.statementAdmitted sys claims #[]
                  | x, x_1 => false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShard

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShard

/--
info: @P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShardImported : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {vkBytes : ByteArray} {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksOneShardImported pre vkBytes T balance plain = true →
    ∃ key sys,
      P3.Wire.decodeKey vkBytes = some key ∧
        key.toSystem = some sys ∧
          (∀ (claimsBytes messagesBytes proofBytes : ByteArray),
              P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes =
                match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeMessages messagesBytes,
                  P3.Wire.decodeBatch proofBytes with
                | some expected, some msgs, some b =>
                  P.preambleChecks sys b && P.verifyBatch (P3.v6BatchInit key) sys b &&
                      P3.carriesStatement b expected msgs &&
                    P.statementAdmitted sys expected msgs
                | x, x_1, x_2 => false) ∧
            ∀ (claimsBytes compactBytes : ByteArray),
              P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes =
                match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeCompactV6 key.compactShape compactBytes with
                | some claims, some p => P.singleCheck key sys claims p && P.statementAdmitted sys claims #[]
                | x, x_1 => false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShardImported

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShardImported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShardImported

/--
info: @P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShardNoFixed : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {k : P3.Wire.Key} {plain : Bool},
  P.keyChecksOneShardNoFixed pre k plain = true →
    ∃ sys,
      P3.Wire.decodeKey (P3.Wire.encodeKey k) = some k ∧
        k.toSystem = some sys ∧
          (∀ (claimsBytes messagesBytes proofBytes : ByteArray),
              P.verifyBytes (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes =
                match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeMessages messagesBytes,
                  P3.Wire.decodeBatch proofBytes with
                | some expected, some msgs, some b =>
                  P.preambleChecks sys b && P.verifyBatch (P3.v6BatchInit k) sys b &&
                      P3.carriesStatement b expected msgs &&
                    P.statementAdmitted sys expected msgs
                | x, x_1, x_2 => false) ∧
            ∀ (claimsBytes compactBytes : ByteArray),
              P.verifyCompactSingleBytes (P3.Wire.encodeKey k) claimsBytes compactBytes =
                match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeCompactV6 k.compactShape compactBytes with
                | some claims, some p => P.singleCheck k sys claims p && P.statementAdmitted sys claims #[]
                | x, x_1 => false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShardNoFixed

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShardNoFixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytes_of_keyChecksOneShardNoFixed

/--
info: @P3.KeyChecksProfile.verifyBytesZkSingleOf_of_zkKeyChecksSingleImported : ∀ {P : Stark.Profile}
  {pre : Stark.HidingPreset} {vkBytes : ByteArray} {T : P3.FixedKeygen.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.zkKeyChecksSingleImported pre vkBytes T balance plain = true →
    ∃ key sys,
      P3.Wire.decodeZkKey vkBytes = some key ∧
        key.toSystem = some sys ∧
          ∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes proofBytes : ByteArray),
            P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
              match P3.Wire.decodeClaims claimsBytes, P3.Wire.decodeZkSingle proofBytes with
              | some claims, some p => P.singleCheckZkOf G key sys claims p && P.statementAdmitted sys claims #[]
              | x, x_1 => false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesZkSingleOf_of_zkKeyChecksSingleImported

/--
info: 'Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesZkSingleOf_of_zkKeyChecksSingleImported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecksProfile.verifyBytesZkSingleOf_of_zkKeyChecksSingleImported

/--
info: Stark.Profile.verifyBytesPinned_eq_with : ∀ (P : Stark.Profile)
  (vkBytes claimsBytes messagesBytes proofBytes : ByteArray),
  P.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes =
    Stark.Profile.verifyBytesPinnedWith Stark.quotientLog P vkBytes claimsBytes messagesBytes proofBytes
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned_eq_with

/--
info: 'Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned_eq_with' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned_eq_with

end Cryptix.CertiFRI.Audit128
