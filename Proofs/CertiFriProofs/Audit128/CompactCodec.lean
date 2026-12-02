import CertiFriProofs.P3.VerifyCompactBytes
import CertiFriProofs.P3.VerifyBytesCompactSingleEp1

/-!
# Axiom pins for the compact proof format of Endpoint 1

* Canonicity of the compact decoder (`P3/CompactOracle.lean`) and the round trip of the batch
  encoder (`P3/BatchRoundTrip.lean`); the oracle forms of the two compact verifiers are the
  executable verifiers at keyed BLAKE3.
* Random-oracle soundness of `Profile.verifyCompactSingleBytes`, the single-proof protocol Ix
  ships, at `compact400KBBalanced`, `ultraCompact400KBZk` (non-hiding) and `compact400KBFast`
  (`P3/VerifyBytesCompactSingleEp1.lean`, from `P3/VerifyBytesCompactSingleKeyed.lean`,
  `P3/VerifyBytesCompactSingleSound.lean`, `P3/ByteFaithfulSingle.lean`,
  `P3/UnpinnedWalkSingle.lean` and the ideal-model theorems of `Exec/Stark/SingleMulti.lean`,
  `P3/GoldilocksExt3SingleMulti.lean`).
* Random-oracle soundness of `Profile.verifyCompactBytes`, the same bytes as a batch of one
  shard (`P3/VerifyCompactBytes.lean`).
-/

namespace CertiFri.Audit128.CompactCodec

/-- info: 'CertiFri.P3.Wire.decodeCompactV6_canonical' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Wire.decodeCompactV6_canonical

/-- info: 'CertiFri.P3.Wire.decodeBatch_encodeBatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Wire.decodeBatch_encodeBatch

/-- info: 'CertiFri.Stark.Profile.verifyCompactBytesOf_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyCompactBytesOf_keyedDigest

/-- info: 'CertiFri.Stark.Profile.verifyCompactSingleBytesOf_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyCompactSingleBytesOf_keyedDigest

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_compact400KBBalanced_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_compact400KBBalanced_checked_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_compact400KBBalanced_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_compact400KBBalanced_checked_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_singleNoFixedField_compact400KBBalanced_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_singleNoFixedField_compact400KBBalanced_checked_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_ultraCompact400KBZk_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_ultraCompact400KBZk_checked_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_ultraCompact400KBZk_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_ultraCompact400KBZk_checked_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_singleNoFixedField_ultraCompact400KBZk_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_singleNoFixedField_ultraCompact400KBZk_checked_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_compact400KBFast_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_compact400KBFast_checked_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_compact400KBFast_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_compact400KBFast_checked_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_singleNoFixedField_compact400KBFast_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_singleNoFixedField_compact400KBFast_checked_sq

end CertiFri.Audit128.CompactCodec
