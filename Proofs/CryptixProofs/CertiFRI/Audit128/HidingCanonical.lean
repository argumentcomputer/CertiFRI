import CryptixProofs.CertiFRI.P3.HidingCanonical

/-!
# Audit of the canonical grinding witnesses of the hiding verifiers

Locks the statements (`#check`) and pins the axioms (`#print axioms`) of the theorems that the
hiding byte-level verifiers (single proof, batch and compact) reject a proof carrying a nonzero
grinding witness in a phase the profile does not grind (`P3/HidingCanonical.lean`), and of the
lemmas on the check they run (`Profile.powWitnessCanonicalZk`, `Cryptix/CertiFRI/P3/VerifyBytesZk.lean`):
the standard axioms only.
-/

namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: @Stark.Profile.powWitnessCanonicalZk_iff : ∀ {P : Stark.Profile} {p : P3.Wire.ZkShardProof},
  P.powWitnessCanonicalZk p = true ↔
    (P.fri.commitPowBits = 0 → ∀ w ∈ p.openingProof.commitPowWitnesses, w = 0) ∧
      (P.fri.queryPowBits = 0 → p.openingProof.queryPowWitness = 0)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Profile.powWitnessCanonicalZk_iff

/--
info: 'Cryptix.CertiFRI.Stark.Profile.powWitnessCanonicalZk_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Profile.powWitnessCanonicalZk_iff

/--
info: @Stark.Profile.powWitnessCanonicalZk_eq_false : ∀ {P : Stark.Profile} {p : P3.Wire.ZkShardProof},
  (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
      P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0 →
    P.powWitnessCanonicalZk p = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Profile.powWitnessCanonicalZk_eq_false

/--
info: 'Cryptix.CertiFRI.Stark.Profile.powWitnessCanonicalZk_eq_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Profile.powWitnessCanonicalZk_eq_false

/--
info: @Stark.Profile.preambleChecksZk_spec : ∀ {P : Stark.Profile} {sys : Stark.System P3.Goldilocks P3.Digest}
  {b : P3.Wire.ZkBatch},
  P.preambleChecksZk sys b = true →
    Stark.Admissible.batchCoveredOk P.bounds b = true ∧
      (P.rejectInactivePreprocessed = true → Stark.Admissible.fixedActiveOk sys b.preamble = true) ∧
        ∀ p ∈ b.proofs, P.powWitnessCanonicalZk p = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Profile.preambleChecksZk_spec

/--
info: 'Cryptix.CertiFRI.Stark.Profile.preambleChecksZk_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Profile.preambleChecksZk_spec

/--
info: @Stark.Profile.singleCheckZkOf_powWitnessCanonicalZk : ∀ {P : Stark.Profile} {G : P3.DomainSep.KeyedInput → P3.Digest}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest} {claims : Array (Array P3.Goldilocks)}
  {p : P3.Wire.ZkShardProof}, P.singleCheckZkOf G key sys claims p = true → P.powWitnessCanonicalZk p = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Profile.singleCheckZkOf_powWitnessCanonicalZk

/--
info: 'Cryptix.CertiFRI.Stark.Profile.singleCheckZkOf_powWitnessCanonicalZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Profile.singleCheckZkOf_powWitnessCanonicalZk

/--
info: @P3.HidingCanonical.batchCheckZkOf_powWitnessCanonicalZk : ∀ {P : Stark.Profile}
  {G : P3.DomainSep.KeyedInput → P3.Digest} {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {b : P3.Wire.ZkBatch}, P.batchCheckZkOf G key sys b = true → ∀ p ∈ b.proofs, P.powWitnessCanonicalZk p = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HidingCanonical.batchCheckZkOf_powWitnessCanonicalZk

/--
info: 'Cryptix.CertiFRI.P3.HidingCanonical.batchCheckZkOf_powWitnessCanonicalZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.HidingCanonical.batchCheckZkOf_powWitnessCanonicalZk

/--
info: @P3.HidingCanonical.verifyBytesZkSingleOf_rejects_nonzero_pow : ∀ {P : Stark.Profile}
  {G : P3.DomainSep.KeyedInput → P3.Digest} {vkBytes claimsBytes proofBytes : ByteArray} {p : P3.Wire.ZkShardProof},
  P3.Wire.decodeZkSingle proofBytes = some p →
    (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
        P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0 →
      P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZkSingleOf_rejects_nonzero_pow

/--
info: 'Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZkSingleOf_rejects_nonzero_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZkSingleOf_rejects_nonzero_pow

/--
info: @P3.HidingCanonical.verifyBytesZkOf_rejects_nonzero_pow : ∀ {P : Stark.Profile}
  {G : P3.DomainSep.KeyedInput → P3.Digest} {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
  {b : P3.Wire.ZkBatch} {p : P3.Wire.ZkShardProof},
  P3.Wire.decodeZkBatch proofBytes = some b →
    p ∈ b.proofs →
      (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
          P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0 →
        P.verifyBytesZkOf G vkBytes claimsBytes messagesBytes proofBytes = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZkOf_rejects_nonzero_pow

/--
info: 'Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZkOf_rejects_nonzero_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZkOf_rejects_nonzero_pow

/--
info: @P3.HidingCanonical.verifyCompactZkBytesOf_rejects_nonzero_pow : ∀ {P : Stark.Profile}
  {G : P3.DomainSep.KeyedInput → P3.Digest} {vkBytes claimsBytes compactBytes : ByteArray} {key : P3.Wire.ZkKey}
  {p : P3.Wire.ZkShardProof},
  P3.Wire.decodeZkKey vkBytes = some key →
    P3.Wire.decodeCompactV6Zk key.compactShape compactBytes = some p →
      (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
          P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0 →
        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HidingCanonical.verifyCompactZkBytesOf_rejects_nonzero_pow

/--
info: 'Cryptix.CertiFRI.P3.HidingCanonical.verifyCompactZkBytesOf_rejects_nonzero_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.HidingCanonical.verifyCompactZkBytesOf_rejects_nonzero_pow

/--
info: @P3.HidingCanonical.verifyBytesZkSingle_rejects_nonzero_pow : ∀ {P : Stark.Profile}
  {vkBytes claimsBytes proofBytes : ByteArray} {p : P3.Wire.ZkShardProof},
  P3.Wire.decodeZkSingle proofBytes = some p →
    (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
        P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0 →
      P.verifyBytesZkSingle vkBytes claimsBytes proofBytes = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZkSingle_rejects_nonzero_pow

/--
info: 'Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZkSingle_rejects_nonzero_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZkSingle_rejects_nonzero_pow

/--
info: @P3.HidingCanonical.verifyBytesZk_rejects_nonzero_pow : ∀ {P : Stark.Profile}
  {vkBytes claimsBytes messagesBytes proofBytes : ByteArray} {b : P3.Wire.ZkBatch} {p : P3.Wire.ZkShardProof},
  P3.Wire.decodeZkBatch proofBytes = some b →
    p ∈ b.proofs →
      (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
          P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0 →
        P.verifyBytesZk vkBytes claimsBytes messagesBytes proofBytes = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZk_rejects_nonzero_pow

/--
info: 'Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZk_rejects_nonzero_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.HidingCanonical.verifyBytesZk_rejects_nonzero_pow

/--
info: @P3.HidingCanonical.verifyCompactZkBytes_rejects_nonzero_pow : ∀ {P : Stark.Profile}
  {vkBytes claimsBytes compactBytes : ByteArray} {key : P3.Wire.ZkKey} {p : P3.Wire.ZkShardProof},
  P3.Wire.decodeZkKey vkBytes = some key →
    P3.Wire.decodeCompactV6Zk key.compactShape compactBytes = some p →
      (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
          P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0 →
        P.verifyCompactZkBytes vkBytes claimsBytes compactBytes = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HidingCanonical.verifyCompactZkBytes_rejects_nonzero_pow

/--
info: 'Cryptix.CertiFRI.P3.HidingCanonical.verifyCompactZkBytes_rejects_nonzero_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.HidingCanonical.verifyCompactZkBytes_rejects_nonzero_pow

/--
info: P3.HidingCanonical.compactPresets_commitPowBits_zero : FriParams.compact400KBBalanced.commitPowBits = 0 ∧
  FriParams.ultraCompact400KBZk.commitPowBits = 0 ∧ FriParams.compact400KBFast.commitPowBits = 0
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HidingCanonical.compactPresets_commitPowBits_zero

/--
info: 'Cryptix.CertiFRI.P3.HidingCanonical.compactPresets_commitPowBits_zero' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.HidingCanonical.compactPresets_commitPowBits_zero

/--
info: @P3.HidingCanonical.verifyCompactZkBytesOf_rejects_nonzero_commitPow_preset : ∀ {P : Stark.Profile},
  P.fri = FriParams.compact400KBBalanced ∨ P.fri = FriParams.ultraCompact400KBZk ∨ P.fri = FriParams.compact400KBFast →
    ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {vkBytes claimsBytes compactBytes : ByteArray} {key : P3.Wire.ZkKey}
      {p : P3.Wire.ZkShardProof},
      P3.Wire.decodeZkKey vkBytes = some key →
        P3.Wire.decodeCompactV6Zk key.compactShape compactBytes = some p →
          (∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) →
            P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes = false
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HidingCanonical.verifyCompactZkBytesOf_rejects_nonzero_commitPow_preset

/--
info: 'Cryptix.CertiFRI.P3.HidingCanonical.verifyCompactZkBytesOf_rejects_nonzero_commitPow_preset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.HidingCanonical.verifyCompactZkBytesOf_rejects_nonzero_commitPow_preset

end Cryptix.CertiFRI.Audit128
