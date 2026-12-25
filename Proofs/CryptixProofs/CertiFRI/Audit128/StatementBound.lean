import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedChecked
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedSoundSq
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedFixed
import CryptixProofs.CertiFRI.P3.WireRoundTrip
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed
import CryptixProofs.CertiFRI.Exec.Stark.BalancePinnedBatch
import CryptixProofs.CertiFRI.Exec.Stark.FixedKey
import CryptixProofs.CertiFRI.Exec.Stark.FixedFamily
import CryptixProofs.CertiFRI.Theory.Oracle.QueryCount

/-!
# Axiom pins for the statement-bound pinned soundness chain

* The byte-level soundness of the pinned verifier for keys generated from fixed traces inside the
  random-oracle experiment, with the wire-width hypothesis as a proposition
  (`verifyBytesPinned_soundness_v6_569_keyed`) and as the executable check `Key.wireOk`
  (`verifyBytesPinned_soundness_v6_569_keyed_checked`).
* The byte-level soundness of the pinned verifier for a key fixed in advance, with the round
  error charged per squeeze query (`verifyBytesPinned_soundness_v6_569_sq`).
* The field-level soundness of the pinned batch verifier for a key generated from fixed traces
  (`soundness_pinnedFixed_sq`) and its instance over the cubic extension of Goldilocks
  (`soundness_pinnedFixed_v6_569_checked_sq`).
* Lookup balance of the pinned batch items from the verifier's checks
  (`intBalanced_batchItemsJ_of_checks`, `tableBalance_batchItemsJ_of_checks`).
* Under a collision-free sponge log that knows the Merkle tree of the low-degree extensions of
  the fixed traces, every tuple of the Johnson ball has the interpolants of the fixed columns as
  its fixed coordinates (`inBall_fixed_eq_fixedInterp`).
* The conjunction of a keyed family of doomed predicates has the round error of its members, and
  a log good for the conjunction is good for every member (`hstep_doomedAll`,
  `goodLogSponge_of_doomedAll`).
* What acceptance of `Profile.verifyBytesPinned` means (`verifyBytesPinned_eq_true`).
* The messages decoder reads back the messages encoder (`decodeMessages_encodeMessages`).
* The bad-event theorem counting only the queries in a predicate, from the empty log
  (`prob_hasBad_le_on`).
-/

namespace Cryptix.CertiFRI.Audit128.StatementBound

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixed_v6_569_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixed_v6_569_checked_sq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_pinnedFixed_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_pinnedFixed_sq

/--
info: 'Cryptix.CertiFRI.Exec.Stark.intBalanced_batchItemsJ_of_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.intBalanced_batchItemsJ_of_checks

/--
info: 'Cryptix.CertiFRI.Exec.Stark.tableBalance_batchItemsJ_of_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.tableBalance_batchItemsJ_of_checks

/-- info: 'Cryptix.CertiFRI.Exec.Stark.inBall_fixed_eq_fixedInterp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.inBall_fixed_eq_fixedInterp

/-- info: 'Cryptix.CertiFRI.Exec.Stark.goodLogSponge_of_doomedAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.goodLogSponge_of_doomedAll

/-- info: 'Cryptix.CertiFRI.Exec.Stark.hstep_doomedAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.hstep_doomedAll

/-- info: 'Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned_eq_true

/-- info: 'Cryptix.CertiFRI.P3.Wire.decodeMessages_encodeMessages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Wire.decodeMessages_encodeMessages

/-- info: 'Cryptix.CertiFRI.Oracle.prob_hasBad_le_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.prob_hasBad_le_on

end Cryptix.CertiFRI.Audit128.StatementBound
