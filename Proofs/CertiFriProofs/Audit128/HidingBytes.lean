import CertiFriProofs.Exec.Stark.SoundnessBatchZkClosed
import CertiFriProofs.P3.GoldilocksExt3JohnsonZkClosed
import CertiFriProofs.P3.WireZkRoundTrip
import CertiFriProofs.P3.VerifyBytesZkEp1

/-!
# Axiom audit of hiding (`v6-zk`) soundness

Pins (via `#guard_msgs` on `#print axioms`) the axioms of the soundness theorems for the hiding
verifier: the salted-leaf layer of the ideal model (`Exec/Stark/Hiding*.lean`), the shard-wide
Johnson balls, links and residuals of the hiding shape with one or more active circuits
(`Exec/Stark/JohnsonShard*Zk.lean`, `Exec/Stark/*MaskedZk.lean`), the ideal-model theorems
for the hiding batch verifier (`Exec/Stark/SoundnessBatchZkClosed.lean`), their
`ultraCompact400KBZk` instances (`P3/GoldilocksExt3JohnsonZkClosed.lean`), the hiding wire
round trips (`P3/WireZkRoundTrip.lean`), and the byte-level theorems for `Profile.verifyBytesZk`:
the standard axioms only.
-/

namespace CertiFri.Audit128

/-- info: 'CertiFri.Exec.Stark.exists_shardBallFinsetZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.exists_shardBallFinsetZk

/-- info: 'CertiFri.Exec.Stark.toModel_residual_of_shardTupleZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.toModel_residual_of_shardTupleZk

/-- info: 'CertiFri.Exec.Stark.claimsFailJoint_of_shardZFailJZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.claimsFailJoint_of_shardZFailJZk

/-- info: 'CertiFri.Exec.Stark.lookupSum_of_forall_not_circCFailMasked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.lookupSum_of_forall_not_circCFailMasked

/-- info: 'CertiFri.Exec.Stark.toModel_residual_of_shardTupleZkMasked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.toModel_residual_of_shardTupleZkMasked

/-- info: 'CertiFri.Exec.Stark.claimsFailJoint_of_shardZFailJZkMasked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.claimsFailJoint_of_shardZFailJZkMasked

/-- info: 'CertiFri.Exec.Stark.good_of_sdoomedTensorMultiJMZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.good_of_sdoomedTensorMultiJMZk

/-- info: 'CertiFri.Exec.Stark.unpruneZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.unpruneZk

/-- info: 'CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_closed

/-- info: 'CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Exec.Stark.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_closed

/-- info: 'CertiFri.P3.GoldilocksExt3.ZkKey.maxLogDegree_add_five_le_of_toSystem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.ZkKey.maxLogDegree_add_five_le_of_toSystem

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJZk_ultraCompact400KBZk_closed

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_ultraCompact400KBZk_closed


/-- info: 'CertiFri.P3.TranscriptSimZk.saltEmbed_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TranscriptSimZk.saltEmbed_injective

/-- info: 'CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk

/-- info: 'CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard

end CertiFri.Audit128
