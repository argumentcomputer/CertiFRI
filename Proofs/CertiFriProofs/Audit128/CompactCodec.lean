import CertiFriProofs.P3.VerifyCompactBytes
import CertiFriProofs.P3.VerifyBytesCompactSingleEp1
import CertiFriProofs.P3.VerifyCompactBytesTight
import CertiFriProofs.P3.VerifyBytesCompactSingleTight
import CertiFriProofs.P3.VerifyBytesCompactSingleBase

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
* The tight forms (`P3/VerifyBytesCompactSingleTight.lean`, `P3/VerifyCompactBytesTight.lean`) and the
  base-field forms (`P3/VerifyBytesCompactSingleBase.lean`, `P3/VerifyCompactBytesTight.lean`) of both.
* Signature locks (`#check @`) of every headline theorem.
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


/-! ## Axioms of the tight and base-field forms -/

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_base

/-- info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base

/-- info: 'CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_base

/-! ## Signature locks -/

/--
info: @P3.Wire.decodeCompactV6_canonical : ∀ {sh : P3.Wire.CompactShape} {bytes : ByteArray} {p : P3.Wire.ShardProof},
  P3.Wire.decodeCompactV6 sh bytes = some p → P3.Wire.encodeCompactV6 p = bytes
-/
#guard_msgs in
#check @CertiFri.P3.Wire.decodeCompactV6_canonical

/--
info: P3.Wire.decodeBatch_encodeBatch : ∀ (b : P3.Wire.Batch),
  P3.Wire.batchWireOk b = true → P3.Wire.decodeBatch (P3.Wire.encodeBatch b) = some b
-/
#guard_msgs in
#check @CertiFri.P3.Wire.decodeBatch_encodeBatch

/--
info: Stark.Profile.verifyCompactBytesOf_keyedDigest : ∀ (P : Stark.Profile) (vkBytes claimsBytes compactBytes : ByteArray),
  P.verifyCompactBytesOf P3.Encoding.keyedDigest vkBytes claimsBytes compactBytes =
    P.verifyCompactBytes vkBytes claimsBytes compactBytes
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyCompactBytesOf_keyedDigest

/--
info: Stark.Profile.verifyCompactSingleBytesOf_keyedDigest : ∀ (P : Stark.Profile)
  (vkBytes claimsBytes compactBytes : ByteArray),
  P.verifyCompactSingleBytesOf P3.Encoding.keyedDigest vkBytes claimsBytes compactBytes =
    P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyCompactSingleBytesOf_keyedDigest

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactSingleBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost
                                      (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2) (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactSingleBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_tight : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_tight : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactSingleBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_tight : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                  (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactSingleBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                                verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                    (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.compact400KBBalanced →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                        P.statementChecks = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                Oracle.OracleComp.run P3.Encoding.keyedDigest
                                      (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                    P3.Wire.encodeKey k ∧
                                  (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                      (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                          [] out l →
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                          P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                        P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes
                                            compactBytes) ∧
                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      have SQ :=
                                        P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      have c := P.bounds.shards + 11;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier
                                            (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N)
                                            verifyM ∧
                                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                            (Q : ℕ),
                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                              ∀ (output : A → ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyCompactSingleBytesOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2 =
                                                              true) ∧
                                                        ¬Exec.Stark.OneShardStatementHoldsPlainBase
                                                            P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                            P.bounds
                                                            (P3.Wire.compactSingleOf
                                                                (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                      (p.1,
                                                        P3.Wire.compactSingleOf
                                                          (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                          (output p.2).1 (output p.2).2))
                                                    [] ≤
                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                          ↑(NT + Q + (NT + N))) /
                                                        2 ^ 256 +
                                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                        (↑(c * (NT + Q + (NT + N))) + 1) /
                                                      2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactSingleBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost
                                      (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2) (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactSingleBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_tight : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_tight : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactSingleBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_tight : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                  (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactSingleBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                                verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                    (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.ultraCompact400KBZk →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                        P.statementChecks = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                Oracle.OracleComp.run P3.Encoding.keyedDigest
                                      (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                    P3.Wire.encodeKey k ∧
                                  (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                      (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                          [] out l →
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                          P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                        P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes
                                            compactBytes) ∧
                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      have SQ :=
                                        P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      have c := P.bounds.shards + 11;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier
                                            (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N)
                                            verifyM ∧
                                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                            (Q : ℕ),
                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                              ∀ (output : A → ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyCompactSingleBytesOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2 =
                                                              true) ∧
                                                        ¬Exec.Stark.OneShardStatementHoldsPlainBase
                                                            P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                            P.bounds
                                                            (P3.Wire.compactSingleOf
                                                                (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                      (p.1,
                                                        P3.Wire.compactSingleOf
                                                          (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                          (output p.2).1 (output p.2).2))
                                                    [] ≤
                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                          ↑(NT + Q + (NT + N))) /
                                                        2 ^ 256 +
                                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                        (↑(c * (NT + Q + (NT + N))) + 1) /
                                                      2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactSingleBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost
                                      (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2) (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactSingleBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_tight : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_tight : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactSingleBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_tight : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                  (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactSingleBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                                verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                    (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.compact400KBFast →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                        P.statementChecks = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                Oracle.OracleComp.run P3.Encoding.keyedDigest
                                      (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                    P3.Wire.encodeKey k ∧
                                  (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                      (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                          [] out l →
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                          P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                        P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes
                                            compactBytes) ∧
                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      have SQ :=
                                        P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      have c := P.bounds.shards + 11;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier
                                            (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N)
                                            verifyM ∧
                                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                            (Q : ℕ),
                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                              ∀ (output : A → ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyCompactSingleBytesOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2 =
                                                              true) ∧
                                                        ¬Exec.Stark.OneShardStatementHoldsPlainBase
                                                            P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                            P.bounds
                                                            (P3.Wire.compactSingleOf
                                                                (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                      (p.1,
                                                        P3.Wire.compactSingleOf
                                                          (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                          (output p.2).1 (output p.2).2))
                                                    [] ≤
                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                          ↑(NT + Q + (NT + N))) /
                                                        2 ^ 256 +
                                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                        (↑(c * (NT + Q + (NT + N))) + 1) /
                                                      2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_base : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_base : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_base : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_base : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_base

end CertiFri.Audit128.CompactCodec
