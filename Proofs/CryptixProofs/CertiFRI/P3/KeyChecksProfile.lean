import CryptixProofs.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyed
import Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
import Cryptix.CertiFRI.P3.Compact
import Cryptix.CertiFRI.P3.ZkKeyChecks

/-!
# A key that passes a checker is one its verifier reads proofs for

The checkers of `Cryptix/CertiFRI/P3/KeyChecks.lean` and `Cryptix/CertiFRI/P3/ZkKeyChecks.lean` run, besides the
hypotheses of the theorems they serve, the flag and parameter checks that their verifier makes on
the key and the profile before it reads a proof (`KeyChecks.pinnedGateOk`,
`KeyChecks.oneShardGateOk`, `ZkKeyChecks.gateOk`). This file proves what that gives, in two
directions.

* **The key has the profile's parameters** (`*_profile`): a checker that returns `true` for a
  profile `P` at a preset `pre` gives a key whose FRI parameters (blowup, final-polynomial length,
  arity, number of queries, both grinding widths) are those of `P`, which has the parameters of
  `pre`; whose Merkle cap has a single root; whose pinning flag is the one of the verifier the
  checker is for, and that of `P`; and `P` is hiding exactly for the hiding checker. For a hiding
  key, the profile has exactly the preset's parameters, and the key's least log trace height is
  the one its parameters determine (`minZkLogDegree`). The salt length of a hiding proof is a
  constant of the wire format (`DomainSep.saltLen`), not a field of the key.
* **Completeness of the checks** (`*_of_*`): a checker that returns `true` gives the key and its
  system, such that the verifier, on every claims, messages and proof bytes, is its checks of the
  proof alone: the profile's flags and the key's parameters never make it reject. An honest proof
  for a key that passes a checker is therefore not rejected for a parameter or flag of the profile.
  For a key generated from a template `k₀`, this holds of the key with every root.

`Profile.verifyBytesPinned` and `Profile.verifyBytesPinnedWeak` are
`Profile.verifyBytesPinnedWith` at `quotientLog` and at `fun _ => 0`
(`Profile.verifyBytesPinned_eq_with`, definitionally), so the statements about
`verifyBytesPinnedWith` cover both. `Profile.verifyCompactZkBytesOf` runs
`Profile.verifyBytesZkSingleOf` on the decoded compact proof.
-/

namespace Cryptix.CertiFRI.P3.KeyChecksProfile

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteLinkPinnedFixed

/-! ## The systems of a key -/

/-- The pinned system of a key: the key carries the pinning flag and a cap of one root, and the
system has the key's FRI parameters. -/
theorem toPinnedSystem_params {k : Key} {sys : System Goldilocks Digest}
    (h : k.toPinnedSystem = some sys) :
    k.params.stage1Pinning = true ∧ k.params.capHeight = 0 ∧ sys.fri = k.params.toFriParams := by
  unfold Key.toPinnedSystem Key.buildSystem at h
  by_cases h₁ : k.params.stage1Pinning = true <;> by_cases h₂ : (k.params.capHeight != 0) = true
  all_goals simp only [h₁, h₂, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at h
  obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h₂
  exact ⟨h₁, h₂, rfl⟩

/-- The system of a key without stage-1 pinning: the key does not carry the pinning flag, has a
cap of one root, and the system has the key's FRI parameters. -/
theorem toSystem_params {k : Key} {sys : System Goldilocks Digest} (h : k.toSystem = some sys) :
    k.params.stage1Pinning = false ∧ k.params.capHeight = 0 ∧ sys.fri = k.params.toFriParams := by
  unfold Key.toSystem Key.buildSystem at h
  by_cases h₁ : k.params.stage1Pinning = true <;> by_cases h₂ : (k.params.capHeight != 0) = true
  all_goals simp only [h₁, h₂, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at h
  obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h₂
  exact ⟨by simpa using h₁, h₂, rfl⟩

/-- The system of a hiding key: as `toSystem_params`, for the key it carries. -/
theorem zkToSystem_params {k : ZkKey} {sys : System Goldilocks Digest}
    (h : k.toSystem = some sys) :
    k.key.params.stage1Pinning = false ∧ k.key.params.capHeight = 0 ∧
      sys.fri = k.key.params.toFriParams := by
  unfold ZkKey.toSystem Key.buildSystem at h
  by_cases h₁ : k.key.params.stage1Pinning = true <;>
    by_cases h₂ : (k.key.params.capHeight != 0) = true
  all_goals simp only [h₁, h₂, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at h
  obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h₂
  exact ⟨by simpa using h₁, h₂, rfl⟩

/-- The system of the template with the commitment `d`, without stage-1 pinning, is
`sys.withFixedCommit d`. -/
theorem keyWith_toSystem' {k₀ : Key} {sys : System Goldilocks Digest}
    (hs : (keyWith k₀ default).toSystem = some sys) (d : Digest) :
    (keyWith k₀ d).toSystem = some (sys.withFixedCommit d) := by
  unfold Key.toSystem Key.buildSystem at hs ⊢
  by_cases h₁ : k₀.params.stage1Pinning = true <;> by_cases h₂ : (k₀.params.capHeight != 0) = true
  all_goals simp only [keyWith, h₁, h₂, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at hs ⊢
  cases hs
  rfl

/-! ## The gates -/

/-- What `KeyChecks.pinnedGateOk` says. -/
theorem pinnedGateOk_spec {P : Profile} {sys : System Goldilocks Digest}
    (h : KeyChecks.pinnedGateOk P sys = true) :
    P.zk = false ∧ P.stage1Pinning = true ∧ sys.fri = P.fri := by
  simp only [KeyChecks.pinnedGateOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- What `KeyChecks.oneShardGateOk` says. -/
theorem oneShardGateOk_spec {P : Profile} {sys : System Goldilocks Digest}
    (h : KeyChecks.oneShardGateOk P sys = true) :
    P.zk = false ∧ P.stage1Pinning = false ∧ sys.fri = P.fri := by
  simp only [KeyChecks.oneShardGateOk, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- What `ZkKeyChecks.gateOk` says. -/
theorem zkGateOk_spec {P : Profile} {sys : System Goldilocks Digest}
    (h : ZkKeyChecks.gateOk P sys = true) :
    P.zk = true ∧ P.stage1Pinning = false ∧ sys.fri = P.fri := by
  simp only [ZkKeyChecks.gateOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## The verifiers past their gates -/

/-- `Profile.verifyBytesPinnedWith`, for a key whose pinned system passes the gate, is its checks
of the proof. -/
theorem verifyBytesPinnedWith_of_gate {P : Profile} {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toPinnedSystem = some sys) (hg : KeyChecks.pinnedGateOk P sys = true)
    (qlog : Circuit Goldilocks → Nat) (claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesPinnedWith qlog vkBytes claimsBytes messagesBytes proofBytes =
      match decodeClaims claimsBytes, decodeMessages messagesBytes,
        decodeBatchPinned proofBytes with
      | some expected, some msgs, some pb =>
        P.pinnedPreambleChecks sys pb.batch
          && P.verifyBatchPinnedWith qlog (v6BatchInit key) sys pb
          && carriesStatement pb.batch expected msgs
          && P.statementAdmitted sys expected msgs
      | _, _, _ => false := by
  obtain ⟨hzk, hpin, hfri⟩ := pinnedGateOk_spec hg
  unfold Profile.verifyBytesPinnedWith
  simp only [hzk, hpin, hk, hs, hfri, Bool.not_true, Bool.or_false, Bool.false_eq_true,
    ne_eq, not_true_eq_false, ↓reduceIte]
  rfl

/-- `Profile.verifyBytes`, for a key whose system passes the gate, is its checks of the proof. -/
theorem verifyBytes_of_gate {P : Profile} {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hg : KeyChecks.oneShardGateOk P sys = true)
    (claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes =
      match decodeClaims claimsBytes, decodeMessages messagesBytes, decodeBatch proofBytes with
      | some expected, some msgs, some b =>
        P.preambleChecks sys b
          && P.verifyBatch (v6BatchInit key) sys b
          && carriesStatement b expected msgs
          && P.statementAdmitted sys expected msgs
      | _, _, _ => false := by
  obtain ⟨hzk, hpin, hfri⟩ := oneShardGateOk_spec hg
  unfold Profile.verifyBytes Profile.preambleOk
  simp only [hzk, hpin, hk, hs, hfri, Bool.not_false, Bool.and_true, Bool.false_eq_true,
    ne_eq, not_true_eq_false, ↓reduceIte]
  rfl

/-- `Profile.verifyCompactSingleBytes`, for a key whose system passes the gate, is its checks of
the proof. -/
theorem verifyCompactSingleBytes_of_gate {P : Profile} {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hg : KeyChecks.oneShardGateOk P sys = true)
    (claimsBytes compactBytes : ByteArray) :
    P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes =
      match decodeClaims claimsBytes, decodeCompactV6 key.compactShape compactBytes with
      | some claims, some p => P.singleCheck key sys claims p && P.statementAdmitted sys claims #[]
      | _, _ => false := by
  obtain ⟨hzk, hpin, hfri⟩ := oneShardGateOk_spec hg
  unfold Profile.verifyCompactSingleBytes
  simp only [hzk, hpin, hk, hs, hfri, Bool.or_false, Bool.false_eq_true,
    ne_eq, not_true_eq_false, ↓reduceIte]
  rfl

/-- `Profile.verifyBytesZkSingleOf`, for a hiding key whose system passes the gate, is its checks
of the proof. -/
theorem verifyBytesZkSingleOf_of_gate {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    {sys : System Goldilocks Digest} (hk : decodeZkKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hg : ZkKeyChecks.gateOk P sys = true)
    (G : DomainSep.KeyedInput → Digest) (claimsBytes proofBytes : ByteArray) :
    P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
      match decodeClaims claimsBytes, decodeZkSingle proofBytes with
      | some claims, some p =>
        P.singleCheckZkOf G key sys claims p && P.statementAdmitted sys claims #[]
      | _, _ => false := by
  obtain ⟨hzk, hpin, hfri⟩ := zkGateOk_spec hg
  unfold Profile.verifyBytesZkSingleOf
  simp only [hzk, hpin, hk, hs, hfri, Bool.not_true, Bool.or_false, Bool.false_eq_true,
    ne_eq, not_true_eq_false, ↓reduceIte]
  rfl

/-! ## The checkers of the pinned verifier -/

theorem keyChecksPinned_gate {P : Profile} {pre : Preset} {k₀ : Key}
    {T : FixedKeygen.FixedTrace Goldilocks}
    {balance plain : Bool} (h : P.keyChecksPinned pre k₀ T balance plain = true) :
    ∃ sys, (keyWith k₀ default).toPinnedSystem = some sys ∧ k₀.wireOk = true ∧
      (keyWith k₀ default).check = true ∧ KeyChecks.pinnedSysOk P pre sys balance plain = true ∧
      KeyChecks.pinnedGateOk P sys = true := by
  unfold Profile.keyChecksPinned at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i sys hsys
    simp only [Bool.and_eq_true] at h
    exact ⟨sys, hsys, h.1.1.1.1, h.1.1.1.2, h.1.2, h.2⟩

theorem keyChecksPinnedImported_gate {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksPinnedImported pre vkBytes T balance plain = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toPinnedSystem = some sys ∧
      KeyChecks.pinnedSysOk P pre sys balance plain = true ∧
      KeyChecks.pinnedGateOk P sys = true := by
  unfold Profile.keyChecksPinnedImported at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i k hk
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i sys hsys
      simp only [Bool.and_eq_true] at h
      exact ⟨k, sys, hk, hsys, h.1.2, h.2⟩

theorem keyChecksPinnedNoFixed_gate {P : Profile} {pre : Preset} {k : Key} {balance plain : Bool}
    (h : P.keyChecksPinnedNoFixed pre k balance plain = true) :
    ∃ sys, k.toPinnedSystem = some sys ∧ k.wireOk = true ∧ k.check = true ∧
      KeyChecks.pinnedSysOk P pre sys balance plain = true ∧
      KeyChecks.pinnedGateOk P sys = true := by
  unfold Profile.keyChecksPinnedNoFixed at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i sys hsys
    simp only [Bool.and_eq_true] at h
    exact ⟨sys, hsys, h.1.1.1.1, h.1.1.1.2, h.1.2, h.2⟩

/-- **A template that passes `keyChecksPinned` has the profile's parameters**: its FRI parameters
are the profile's, which are those of the preset; it carries the pinning flag and a cap of one
root; and the profile is not hiding and asks for pinning. -/
theorem keyChecksPinned_profile {P : Profile} {pre : Preset} {k₀ : Key}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksPinned pre k₀ T balance plain = true) :
    k₀.params.toFriParams = P.fri ∧ pre.friOk P = true ∧ k₀.params.stage1Pinning = true ∧
      k₀.params.capHeight = 0 ∧ P.zk = false ∧ P.stage1Pinning = true := by
  obtain ⟨sys, hs, -, -, hsys, hg⟩ := keyChecksPinned_gate h
  obtain ⟨hzk, hpin, hfri⟩ := pinnedGateOk_spec hg
  obtain ⟨hk1, hcap, hsf⟩ := toPinnedSystem_params hs
  exact ⟨hsf ▸ hfri, (KeyChecked.pinnedSysOk_spec hsys).2.1, hk1, hcap, hzk, hpin⟩

/-- **A key that passes `keyChecksPinnedImported` has the profile's parameters**: as
`keyChecksPinned_profile`, for the key the bytes decode to. -/
theorem keyChecksPinnedImported_profile {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksPinnedImported pre vkBytes T balance plain = true) :
    ∃ k, decodeKey vkBytes = some k ∧ k.params.toFriParams = P.fri ∧ pre.friOk P = true ∧
      k.params.stage1Pinning = true ∧ k.params.capHeight = 0 ∧ P.zk = false ∧
      P.stage1Pinning = true := by
  obtain ⟨k, sys, hk, hs, hsys, hg⟩ := keyChecksPinnedImported_gate h
  obtain ⟨hzk, hpin, hfri⟩ := pinnedGateOk_spec hg
  obtain ⟨hk1, hcap, hsf⟩ := toPinnedSystem_params hs
  exact ⟨k, hk, hsf ▸ hfri, (KeyChecked.pinnedSysOk_spec hsys).2.1, hk1, hcap, hzk, hpin⟩

/-- **A key that passes `keyChecksPinnedNoFixed` has the profile's parameters**: as
`keyChecksPinned_profile`. -/
theorem keyChecksPinnedNoFixed_profile {P : Profile} {pre : Preset} {k : Key}
    {balance plain : Bool} (h : P.keyChecksPinnedNoFixed pre k balance plain = true) :
    k.params.toFriParams = P.fri ∧ pre.friOk P = true ∧ k.params.stage1Pinning = true ∧
      k.params.capHeight = 0 ∧ P.zk = false ∧ P.stage1Pinning = true := by
  obtain ⟨sys, hs, -, -, hsys, hg⟩ := keyChecksPinnedNoFixed_gate h
  obtain ⟨hzk, hpin, hfri⟩ := pinnedGateOk_spec hg
  obtain ⟨hk1, hcap, hsf⟩ := toPinnedSystem_params hs
  exact ⟨hsf ▸ hfri, (KeyChecked.pinnedSysOk_spec hsys).2.1, hk1, hcap, hzk, hpin⟩

/-- **Completeness of `keyChecksPinned`**: for a template that passes it, the key with every root
`d` decodes from its bytes to a pinned system on which the pinned verifier (`verifyBytesPinned`
at `qlog = quotientLog`, `verifyBytesPinnedWeak` at `fun _ => 0`) is its checks of the proof. -/
theorem verifyBytesPinnedWith_of_keyChecksPinned {P : Profile} {pre : Preset} {k₀ : Key}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksPinned pre k₀ T balance plain = true) (d : Digest) :
    ∃ sys, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d) ∧
      (keyWith k₀ d).toPinnedSystem = some sys ∧
      ∀ (qlog : Circuit Goldilocks → Nat) (claimsBytes messagesBytes proofBytes : ByteArray),
        P.verifyBytesPinnedWith qlog (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
            proofBytes =
          match decodeClaims claimsBytes, decodeMessages messagesBytes,
            decodeBatchPinned proofBytes with
          | some expected, some msgs, some pb =>
            P.pinnedPreambleChecks sys pb.batch
              && P.verifyBatchPinnedWith qlog (v6BatchInit (keyWith k₀ d)) sys pb
              && carriesStatement pb.batch expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false := by
  obtain ⟨sys, hs, hw, hck, -, hg⟩ := keyChecksPinned_gate h
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck d
  have hs' := VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hs d
  have hg' : KeyChecks.pinnedGateOk P (sys.withFixedCommit d) = true := hg
  exact ⟨_, hdec, hs', fun qlog => verifyBytesPinnedWith_of_gate hdec hs' hg' qlog⟩

/-- **Completeness of `keyChecksPinnedImported`**: the key bytes that pass it decode to a key with
a pinned system on which the pinned verifier is its checks of the proof. -/
theorem verifyBytesPinnedWith_of_keyChecksPinnedImported {P : Profile} {pre : Preset}
    {vkBytes : ByteArray} {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksPinnedImported pre vkBytes T balance plain = true) :
    ∃ key sys, decodeKey vkBytes = some key ∧ key.toPinnedSystem = some sys ∧
      ∀ (qlog : Circuit Goldilocks → Nat) (claimsBytes messagesBytes proofBytes : ByteArray),
        P.verifyBytesPinnedWith qlog vkBytes claimsBytes messagesBytes proofBytes =
          match decodeClaims claimsBytes, decodeMessages messagesBytes,
            decodeBatchPinned proofBytes with
          | some expected, some msgs, some pb =>
            P.pinnedPreambleChecks sys pb.batch
              && P.verifyBatchPinnedWith qlog (v6BatchInit key) sys pb
              && carriesStatement pb.batch expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false := by
  obtain ⟨k, sys, hk, hs, -, hg⟩ := keyChecksPinnedImported_gate h
  exact ⟨k, sys, hk, hs, fun qlog => verifyBytesPinnedWith_of_gate hk hs hg qlog⟩

/-- **Completeness of `keyChecksPinnedNoFixed`**: a key that passes it, encoded, decodes back to
itself, with a pinned system on which the pinned verifier is its checks of the proof. -/
theorem verifyBytesPinnedWith_of_keyChecksPinnedNoFixed {P : Profile} {pre : Preset} {k : Key}
    {balance plain : Bool} (h : P.keyChecksPinnedNoFixed pre k balance plain = true) :
    ∃ sys, decodeKey (encodeKey k) = some k ∧ k.toPinnedSystem = some sys ∧
      ∀ (qlog : Circuit Goldilocks → Nat) (claimsBytes messagesBytes proofBytes : ByteArray),
        P.verifyBytesPinnedWith qlog (encodeKey k) claimsBytes messagesBytes proofBytes =
          match decodeClaims claimsBytes, decodeMessages messagesBytes,
            decodeBatchPinned proofBytes with
          | some expected, some msgs, some pb =>
            P.pinnedPreambleChecks sys pb.batch
              && P.verifyBatchPinnedWith qlog (v6BatchInit k) sys pb
              && carriesStatement pb.batch expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false := by
  obtain ⟨sys, hs, hw, hck, -, hg⟩ := keyChecksPinnedNoFixed_gate h
  have hdec := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hdec, hs, fun qlog => verifyBytesPinnedWith_of_gate hdec hs hg qlog⟩

/-! ## The checkers of the one-shard verifiers -/

theorem keyChecksOneShard_gate {P : Profile} {pre : Preset} {k₀ : Key}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksOneShard pre k₀ T balance plain = true) :
    ∃ sys, (keyWith k₀ default).toSystem = some sys ∧ k₀.wireOk = true ∧
      (keyWith k₀ default).check = true ∧ KeyChecks.oneShardSysOk P pre sys balance plain = true ∧
      KeyChecks.oneShardGateOk P sys = true := by
  unfold Profile.keyChecksOneShard at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i sys hsys
    simp only [Bool.and_eq_true] at h
    exact ⟨sys, hsys, h.1.1.1.1, h.1.1.1.2, h.1.2, h.2⟩

theorem keyChecksOneShardImported_gate {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksOneShardImported pre vkBytes T balance plain = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
      KeyChecks.oneShardSysOk P pre sys balance plain = true ∧
      KeyChecks.oneShardGateOk P sys = true := by
  unfold Profile.keyChecksOneShardImported at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i k hk
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i sys hsys
      simp only [Bool.and_eq_true] at h
      exact ⟨k, sys, hk, hsys, h.1.2, h.2⟩

theorem keyChecksOneShardNoFixed_gate {P : Profile} {pre : Preset} {k : Key} {plain : Bool}
    (h : P.keyChecksOneShardNoFixed pre k plain = true) :
    ∃ sys, k.toSystem = some sys ∧ k.wireOk = true ∧ k.check = true ∧
      KeyChecks.oneShardSysOk P pre sys false plain = true ∧
      KeyChecks.oneShardGateOk P sys = true := by
  unfold Profile.keyChecksOneShardNoFixed at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i sys hsys
    simp only [Bool.and_eq_true] at h
    exact ⟨sys, hsys, h.1.1.1.1, h.1.1.1.2, h.1.2, h.2⟩

/-- **A template that passes `keyChecksOneShard` has the profile's parameters**: its FRI
parameters are the profile's, which are those of the preset; it does not carry the pinning flag
and has a cap of one root; and the profile is neither hiding nor pinned. -/
theorem keyChecksOneShard_profile {P : Profile} {pre : Preset} {k₀ : Key}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksOneShard pre k₀ T balance plain = true) :
    k₀.params.toFriParams = P.fri ∧ pre.friOk P = true ∧ k₀.params.stage1Pinning = false ∧
      k₀.params.capHeight = 0 ∧ P.zk = false ∧ P.stage1Pinning = false := by
  obtain ⟨sys, hs, -, -, hsys, hg⟩ := keyChecksOneShard_gate h
  obtain ⟨hzk, hpin, hfri⟩ := oneShardGateOk_spec hg
  obtain ⟨hk1, hcap, hsf⟩ := toSystem_params hs
  exact ⟨hsf ▸ hfri, (KeyChecked.oneShardSysOk_spec hsys).1, hk1, hcap, hzk, hpin⟩

/-- **A key that passes `keyChecksOneShardImported` has the profile's parameters**: as
`keyChecksOneShard_profile`, for the key the bytes decode to. -/
theorem keyChecksOneShardImported_profile {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksOneShardImported pre vkBytes T balance plain = true) :
    ∃ k, decodeKey vkBytes = some k ∧ k.params.toFriParams = P.fri ∧ pre.friOk P = true ∧
      k.params.stage1Pinning = false ∧ k.params.capHeight = 0 ∧ P.zk = false ∧
      P.stage1Pinning = false := by
  obtain ⟨k, sys, hk, hs, hsys, hg⟩ := keyChecksOneShardImported_gate h
  obtain ⟨hzk, hpin, hfri⟩ := oneShardGateOk_spec hg
  obtain ⟨hk1, hcap, hsf⟩ := toSystem_params hs
  exact ⟨k, hk, hsf ▸ hfri, (KeyChecked.oneShardSysOk_spec hsys).1, hk1, hcap, hzk, hpin⟩

/-- **A key that passes `keyChecksOneShardNoFixed` has the profile's parameters**: as
`keyChecksOneShard_profile`. -/
theorem keyChecksOneShardNoFixed_profile {P : Profile} {pre : Preset} {k : Key} {plain : Bool}
    (h : P.keyChecksOneShardNoFixed pre k plain = true) :
    k.params.toFriParams = P.fri ∧ pre.friOk P = true ∧ k.params.stage1Pinning = false ∧
      k.params.capHeight = 0 ∧ P.zk = false ∧ P.stage1Pinning = false := by
  obtain ⟨sys, hs, -, -, hsys, hg⟩ := keyChecksOneShardNoFixed_gate h
  obtain ⟨hzk, hpin, hfri⟩ := oneShardGateOk_spec hg
  obtain ⟨hk1, hcap, hsf⟩ := toSystem_params hs
  exact ⟨hsf ▸ hfri, (KeyChecked.oneShardSysOk_spec hsys).1, hk1, hcap, hzk, hpin⟩

/-- **Completeness of `keyChecksOneShard`**: for a template that passes it, the key with every
root `d` decodes from its bytes to a system on which `verifyBytes` and `verifyCompactSingleBytes`
are their checks of the proof. -/
theorem verifyBytes_of_keyChecksOneShard {P : Profile} {pre : Preset} {k₀ : Key}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksOneShard pre k₀ T balance plain = true) (d : Digest) :
    ∃ sys, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d) ∧
      (keyWith k₀ d).toSystem = some sys ∧
      (∀ claimsBytes messagesBytes proofBytes : ByteArray,
        P.verifyBytes (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes proofBytes =
          match decodeClaims claimsBytes, decodeMessages messagesBytes, decodeBatch proofBytes with
          | some expected, some msgs, some b =>
            P.preambleChecks sys b
              && P.verifyBatch (v6BatchInit (keyWith k₀ d)) sys b
              && carriesStatement b expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false) ∧
      ∀ claimsBytes compactBytes : ByteArray,
        P.verifyCompactSingleBytes (encodeKey (keyWith k₀ d)) claimsBytes compactBytes =
          match decodeClaims claimsBytes,
            decodeCompactV6 (keyWith k₀ d).compactShape compactBytes with
          | some claims, some p =>
            P.singleCheck (keyWith k₀ d) sys claims p && P.statementAdmitted sys claims #[]
          | _, _ => false := by
  obtain ⟨sys, hs, hw, hck, -, hg⟩ := keyChecksOneShard_gate h
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck d
  have hs' := keyWith_toSystem' hs d
  have hg' : KeyChecks.oneShardGateOk P (sys.withFixedCommit d) = true := hg
  exact ⟨_, hdec, hs', verifyBytes_of_gate hdec hs' hg',
    verifyCompactSingleBytes_of_gate hdec hs' hg'⟩

/-- **Completeness of `keyChecksOneShardImported`**: the key bytes that pass it decode to a key
with a system on which `verifyBytes` and `verifyCompactSingleBytes` are their checks of the
proof. -/
theorem verifyBytes_of_keyChecksOneShardImported {P : Profile} {pre : Preset}
    {vkBytes : ByteArray} {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksOneShardImported pre vkBytes T balance plain = true) :
    ∃ key sys, decodeKey vkBytes = some key ∧ key.toSystem = some sys ∧
      (∀ claimsBytes messagesBytes proofBytes : ByteArray,
        P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes =
          match decodeClaims claimsBytes, decodeMessages messagesBytes, decodeBatch proofBytes with
          | some expected, some msgs, some b =>
            P.preambleChecks sys b
              && P.verifyBatch (v6BatchInit key) sys b
              && carriesStatement b expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false) ∧
      ∀ claimsBytes compactBytes : ByteArray,
        P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes =
          match decodeClaims claimsBytes, decodeCompactV6 key.compactShape compactBytes with
          | some claims, some p =>
            P.singleCheck key sys claims p && P.statementAdmitted sys claims #[]
          | _, _ => false := by
  obtain ⟨k, sys, hk, hs, -, hg⟩ := keyChecksOneShardImported_gate h
  exact ⟨k, sys, hk, hs, verifyBytes_of_gate hk hs hg, verifyCompactSingleBytes_of_gate hk hs hg⟩

/-- **Completeness of `keyChecksOneShardNoFixed`**: a key that passes it, encoded, decodes back to
itself, with a system on which `verifyBytes` and `verifyCompactSingleBytes` are their checks of
the proof. -/
theorem verifyBytes_of_keyChecksOneShardNoFixed {P : Profile} {pre : Preset} {k : Key}
    {plain : Bool} (h : P.keyChecksOneShardNoFixed pre k plain = true) :
    ∃ sys, decodeKey (encodeKey k) = some k ∧ k.toSystem = some sys ∧
      (∀ claimsBytes messagesBytes proofBytes : ByteArray,
        P.verifyBytes (encodeKey k) claimsBytes messagesBytes proofBytes =
          match decodeClaims claimsBytes, decodeMessages messagesBytes, decodeBatch proofBytes with
          | some expected, some msgs, some b =>
            P.preambleChecks sys b
              && P.verifyBatch (v6BatchInit k) sys b
              && carriesStatement b expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false) ∧
      ∀ claimsBytes compactBytes : ByteArray,
        P.verifyCompactSingleBytes (encodeKey k) claimsBytes compactBytes =
          match decodeClaims claimsBytes, decodeCompactV6 k.compactShape compactBytes with
          | some claims, some p =>
            P.singleCheck k sys claims p && P.statementAdmitted sys claims #[]
          | _, _ => false := by
  obtain ⟨sys, hs, hw, hck, -, hg⟩ := keyChecksOneShardNoFixed_gate h
  have hdec := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  exact ⟨sys, hdec, hs, verifyBytes_of_gate hdec hs hg,
    verifyCompactSingleBytes_of_gate hdec hs hg⟩

/-! ## The checker of hiding keys -/

theorem zkKeyChecksSingleImported_gate {P : Profile} {pre : HidingPreset} {vkBytes : ByteArray}
    {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.zkKeyChecksSingleImported pre vkBytes T balance plain = true) :
    ∃ k sys, decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      ZkKeyChecks.sysOk P pre k sys balance plain = true ∧ ZkKeyChecks.gateOk P sys = true := by
  unfold Profile.zkKeyChecksSingleImported at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i k hk
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i sys hsys
      simp only [Bool.and_eq_true] at h
      exact ⟨k, sys, hk, hsys, h.1.2, h.2⟩

/-- **A hiding key that passes `zkKeyChecksSingleImported` has the preset's parameters**: its FRI
parameters are those of the preset, and so are the profile's; it does not carry the pinning flag
and has a cap of one root; its least log trace height is the one its parameters determine; and
the profile is hiding and not pinned. -/
theorem zkKeyChecksSingleImported_profile {P : Profile} {pre : HidingPreset}
    {vkBytes : ByteArray} {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.zkKeyChecksSingleImported pre vkBytes T balance plain = true) :
    ∃ k, decodeZkKey vkBytes = some k ∧ k.key.params.toFriParams = pre.fri ∧ P.fri = pre.fri ∧
      k.key.params.stage1Pinning = false ∧ k.key.params.capHeight = 0 ∧
      k.minLogDegree = minZkLogDegree pre.fri.numQueries 3 pre.fri.maxLogArity ∧
      P.zk = true ∧ P.stage1Pinning = false := by
  obtain ⟨k, sys, hk, hs, hsys, hg⟩ := zkKeyChecksSingleImported_gate h
  obtain ⟨hzk, hpin, hfri⟩ := zkGateOk_spec hg
  obtain ⟨hk1, hcap, hsf⟩ := zkToSystem_params hs
  have hPpre : P.fri = pre.fri := by
    simp only [ZkKeyChecks.sysOk, Bool.and_eq_true, decide_eq_true_eq] at hsys
    exact hsys.1.1.1.1.1.1.1.1
  have hkf : k.key.params.toFriParams = pre.fri := hsf ▸ hfri.trans hPpre
  have hck : k.check = true := by
    unfold decodeZkKey at hk
    split at hk
    · rename_i k' _
      by_cases hc : k'.check = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hk
        exact hk ▸ hc
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hk
    · exact absurd hk (by simp)
  have hml : k.minLogDegree =
      minZkLogDegree k.key.params.numQueries 3 k.key.params.maxLogArity := by
    simp only [ZkKey.check, ZkKey.paramsOk, Bool.and_eq_true, beq_iff_eq] at hck
    exact hck.1.1.1.2
  have hq : k.key.params.numQueries = pre.fri.numQueries := by rw [← hkf]; rfl
  have ha : k.key.params.maxLogArity = pre.fri.maxLogArity := by rw [← hkf]; rfl
  exact ⟨k, hk, hkf, hPpre, hk1, hcap, hq ▸ ha ▸ hml, hzk, hpin⟩

/-- **Completeness of `zkKeyChecksSingleImported`**: the hiding key bytes that pass it decode to a
key with a system on which the hiding single-proof verifier, against every `G`, is its checks of
the proof. -/
theorem verifyBytesZkSingleOf_of_zkKeyChecksSingleImported {P : Profile} {pre : HidingPreset}
    {vkBytes : ByteArray} {T : FixedKeygen.FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.zkKeyChecksSingleImported pre vkBytes T balance plain = true) :
    ∃ key sys, decodeZkKey vkBytes = some key ∧ key.toSystem = some sys ∧
      ∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes proofBytes : ByteArray),
        P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
          match decodeClaims claimsBytes, decodeZkSingle proofBytes with
          | some claims, some p =>
            P.singleCheckZkOf G key sys claims p && P.statementAdmitted sys claims #[]
          | _, _ => false := by
  obtain ⟨k, sys, hk, hs, -, hg⟩ := zkKeyChecksSingleImported_gate h
  exact ⟨k, sys, hk, hs, fun G => verifyBytesZkSingleOf_of_gate hk hs hg G⟩

end Cryptix.CertiFRI.P3.KeyChecksProfile
