import CryptixProofs.CertiFRI.Exec.Stark.SoundnessBatchZkClosed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonZkClosed
import CryptixProofs.CertiFRI.P3.WireZkRoundTrip
import CryptixProofs.CertiFRI.P3.VerifyBytesZkEp1
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSq
import CryptixProofs.CertiFRI.P3.VerifyBytesZkNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesZkKeyed
import CryptixProofs.CertiFRI.P3.WireZkSingleRoundTrip
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleSound
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleSq
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleImported
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessBatchZkBin
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonZkBinClosed
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleZkSound
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ZkPresets
import CryptixProofs.CertiFRI.P3.VerifyBytesZkPresets
import CryptixProofs.CertiFRI.P3.VerifyBytesZkChecked
import CryptixProofs.CertiFRI.P3.VerifyBytesZkBase
import CryptixProofs.CertiFRI.P3.VerifyBytesZkKeyedBase
import CryptixProofs.CertiFRI.P3.VerifyBytesZkPlainBase

/-!
# Axiom audit of hiding (`v6-zk`) soundness

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the soundness theorems for the hiding
verifier: the salted-leaf layer of the ideal model (`Exec/Stark/Hiding*.lean`), the shard-wide
Johnson balls, links and residuals of the hiding shape with one or more active circuits
(`Exec/Stark/JohnsonShard*Zk.lean`, `Exec/Stark/*MaskedZk.lean`), the ideal-model theorems
for the hiding batch verifier (`Exec/Stark/SoundnessBatchZkClosed.lean`), their
`ultraCompact400KBZk` instances (`P3/GoldilocksExt3JohnsonZkClosed.lean`), the hiding wire
round trips (`P3/WireZkRoundTrip.lean`, `P3/WireZkSingleRoundTrip.lean`), the byte-level theorems
for `Profile.verifyBytesZk` (charging all queries, charging the squeeze queries, with the field
statement of one shard, for generated keys), the ideal and byte-level theorems for hiding single
proofs (`Exec/Stark/SoundnessSingleZk*.lean`, `P3/GoldilocksExt3*ZkSingle*.lean`,
`P3/VerifyBytesZkSingle*.lean`), the closed theorems of the binary hiding verifier
(`Exec/Stark/SoundnessBatchZkBin.lean`, `P3/GoldilocksExt3JohnsonZkBinClosed.lean`), what the
hiding numeric checks prove (`Exec/Stark/AdmissibleZkSound.lean`), the ideal and byte-level
theorems at `compact400KBBalanced` and `compact400KBFast` (`P3/GoldilocksExt3ZkPresets.lean`,
`P3/VerifyBytesZkPresets.lean`) and the byte-level theorems under runnable checks
(`P3/VerifyBytesZkChecked.lean`): the standard axioms only.
-/

namespace Cryptix.CertiFRI.Audit128

/-- info: 'Cryptix.CertiFRI.Exec.Stark.exists_shardBallFinsetZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_shardBallFinsetZk

/--
info: 'Cryptix.CertiFRI.Exec.Stark.toModel_residual_of_shardTupleZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.toModel_residual_of_shardTupleZk

/--
info: 'Cryptix.CertiFRI.Exec.Stark.claimsFailJoint_of_shardZFailJZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.claimsFailJoint_of_shardZFailJZk

/--
info: 'Cryptix.CertiFRI.Exec.Stark.lookupSum_of_forall_not_circCFailMasked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.lookupSum_of_forall_not_circCFailMasked

/--
info: 'Cryptix.CertiFRI.Exec.Stark.toModel_residual_of_shardTupleZkMasked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.toModel_residual_of_shardTupleZkMasked

/--
info: 'Cryptix.CertiFRI.Exec.Stark.claimsFailJoint_of_shardZFailJZkMasked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.claimsFailJoint_of_shardZFailJZkMasked

/-- info: 'Cryptix.CertiFRI.Exec.Stark.good_of_sdoomedTensorMultiJMZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.good_of_sdoomedTensorMultiJMZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.unpruneZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.unpruneZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.ZkKey.maxLogDegree_add_five_le_of_toSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.ZkKey.maxLogDegree_add_five_le_of_toSystem

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed


/-- info: 'Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed_injective

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZk_ultraCompact400KBZk_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZk_ultraCompact400KBZk_sq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyTensorMultiArityPrunedSpongeJZk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyTensorMultiArityPrunedSpongeJZk_closed

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJZkBin_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJZkBin_closed

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJ1ZkBin_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyBatchTensorPrunedSpongeJ1ZkBin_closed

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJZkBin_v6_569_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJZkBin_v6_569_closed

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ1ZkBin_v6_569_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ1ZkBin_v6_569_closed

/-- info: 'Cryptix.CertiFRI.P3.Wire.decodeZkSingle_encodeZkSingle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Wire.decodeZkSingle_encodeZkSingle

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyTensorMultiArityPrunedSpongeJZk_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyTensorMultiArityPrunedSpongeJZk_closed_sq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_sq


/-! ## The hiding numeric checks and the presets `compact400KBBalanced`, `compact400KBFast` -/

/--
info: 'Cryptix.CertiFRI.Stark.Admissible.constraintsNumericOkZk_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.constraintsNumericOkZk_sound

/-- info: 'Cryptix.CertiFRI.Stark.Admissible.numericOkZk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Stark.Admissible.numericOkZk_sound

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_compact400KBBalanced_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_compact400KBBalanced_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_compact400KBBalanced_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_compact400KBBalanced_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJZk_compact400KBBalanced_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJZk_compact400KBBalanced_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_compact400KBBalanced_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_compact400KBBalanced_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorMultiJointJZk_compact400KBFast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_pcsTensorMultiJointJZk_compact400KBFast

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_compact400KBFast_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_compact400KBFast_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_compact400KBFast_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_compact400KBFast_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJZk_compact400KBFast_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJZk_compact400KBFast_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_compact400KBFast_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_compact400KBFast_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_balanced_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_balanced_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_balanced_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_balanced_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_balanced_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_balanced_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_fast_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_fast_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_fast_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_fast_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fast_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fast_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq


/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_balanced_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_balanced_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_balanced_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_balanced_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_balanced_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_balanced_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_balanced_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_fast_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_fast_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_fast_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_fast_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fast_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fast_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_fast_sq_checked

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_fixedZkSingle_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_fixedZkSingle_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingle_ultraCompact400KBZk_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingle_ultraCompact400KBZk_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_sq

/-! ## Sender bound, integer balance and base-field traces of one hiding shard -/

/--
info: 'Cryptix.CertiFRI.Exec.Stark.intLift_senders_batchItemsJT_of_bool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.intLift_senders_batchItemsJT_of_bool

/--
info: 'Cryptix.CertiFRI.Exec.Stark.senderBound_of_not_circCFailMasked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.senderBound_of_not_circCFailMasked

/-- info: 'Cryptix.CertiFRI.Exec.Stark.senderBound_of_not_circCFailMasked_hidingView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.senderBound_of_not_circCFailMasked_hidingView

/--
info: 'Cryptix.CertiFRI.Exec.Stark.senderBound_of_not_circCFail_hidingView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.senderBound_of_not_circCFail_hidingView

/--
info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldZk.lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldZk.lift

/--
info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedZk.lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedZk.lift

/-- info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitnessZk.tableBalanceFp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitnessZk.tableBalanceFp

/-- info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitnessZk.intBalancedTrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitnessZk.intBalancedTrim

/-- info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitnessZk.toInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitnessZk.toInt

/--
info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftZk.toInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftZk.toInt

/-- info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedZk.toInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedZk.toInt

/-- info: 'Cryptix.CertiFRI.Exec.Stark.inShardBallZk_coeff_mem_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.inShardBallZk_coeff_mem_base

/-- info: 'Cryptix.CertiFRI.Exec.Stark.TupleBaseZk.eval_gen_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.TupleBaseZk.eval_gen_pow

/-- info: 'Cryptix.CertiFRI.Exec.Stark.oneShardStatementHoldsFieldLiftBaseZk_of_not_violates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.oneShardStatementHoldsFieldLiftBaseZk_of_not_violates

/-- info: 'Cryptix.CertiFRI.Exec.Stark.oneShardStatementHoldsFieldLiftBaseZk_of_not_singleViolates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.oneShardStatementHoldsFieldLiftBaseZk_of_not_singleViolates

/-- info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftBaseZk.toInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftBaseZk.toInt

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_fieldLift_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_fieldLift_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_sq

/-- info: 'Cryptix.CertiFRI.P3.KeygenZkEq.fixedRootZkWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.KeygenZkEq.fixedRootZkWith_eq

/-- info: 'Cryptix.CertiFRI.P3.KeygenZkEq.fixedRootZkAgrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.KeygenZkEq.fixedRootZkAgrees

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_field_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_field_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_plain_field_sq

/-! ## Generated hiding keys: base-field tuples, sender bound and integer balance -/

/-- info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk.lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk.lift

/-- info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk.toInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk.toInt

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_fixedZkBase_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_fixedZkBase_sq

/-- info: 'Cryptix.CertiFRI.Exec.Stark.soundness_fixedZkSingleBase_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_fixedZkSingleBase_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkBase_ultraCompact400KBZk_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkBase_ultraCompact400KBZk_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingleBase_ultraCompact400KBZk_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingleBase_ultraCompact400KBZk_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_sq

/-! ## Plain zeros and base-field tables of one hiding shard -/

/-- info: 'Cryptix.CertiFRI.Exec.Stark.exists_tableZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_tableZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.exists_stageOneTablesZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_stageOneTablesZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.exists_stageOneTablesFixedZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.exists_stageOneTablesFixedZk

/-- info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftBaseZk.plainBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftBaseZk.plainBase

/-- info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntBaseZk.plainBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntBaseZk.plainBase

/-- info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk.plainBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk.plainBase

/-- info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntFixedBaseZk.plainBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntFixedBaseZk.plainBase

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_sq

end Cryptix.CertiFRI.Audit128
