import CertiFriProofs.P3.Digest32Budget

/-!
# Axiom pins: unique decoding at `(lb 2, q ≥ 160, pow 20)` and the 32-byte digest budget

`#guard_msgs` on `#print axioms` for the `GoldilocksExt3` unique-decoding STARK instance at
`δ = 3071 / 8192` (`P3/GoldilocksExt3Ud160.lean`), the `6 N ≤ 2 ^ 128` corollaries for the
32-byte digest (`P3/Digest32Budget.lean`) and the real arithmetic behind them
(`P3/Budget128Arith.lean`). Every theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`.
-/

/--
info: 'CertiFri.P3.GoldilocksExt3.pcsErrTensor_ud160_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.pcsErrTensor_ud160_le

/--
info: 'CertiFri.P3.GoldilocksExt3.roundErr_ud160_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.roundErr_ud160_le

/--
info: 'CertiFri.P3.GoldilocksExt3.starkErrTensor_ud160_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.starkErrTensor_ud160_le

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160_digest32

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest32

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160_digest64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160_digest64

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest64

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160_digest32_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_ud160_digest32_budget

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest32_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSponge_lookups_ud160_digest32_budget

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest32

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_71_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_71_digest32

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_digest32

/--
info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_digest32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_digest32

/--
info: 'CertiFri.P3.Budget128.ud160_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.Budget128.ud160_rate

/--
info: 'CertiFri.P3.Budget128.ud160_query_160' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.Budget128.ud160_query_160

/--
info: 'CertiFri.P3.Budget128.ud160_query_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.Budget128.ud160_query_le

/--
info: 'CertiFri.P3.Budget128.ud160_pcs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.Budget128.ud160_pcs_le

/--
info: 'CertiFri.P3.Budget128.natCast_div_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.Budget128.natCast_div_le

/--
info: 'CertiFri.P3.Budget128.mul_add_le_mul_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.Budget128.mul_add_le_mul_add

/--
info: 'CertiFri.P3.Budget128.digest32_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.Budget128.digest32_budget

/--
info: 'CertiFri.P3.Budget128.digest32_budget_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CertiFri.P3.Budget128.digest32_budget_nat
