import CertiFriProofs.P3.VerifyBytesPinnedTight
import CertiFriProofs.P3.VerifyBytesPinnedKeyedTight

/-!
# Axiom pins for the tight bound (`Theory/Oracle/QueryCost.lean`, `P3/TranscriptSimCost.lean`,
`P3/ByteLinkHybridCost.lean`, `P3/ByteLinkPinnedCost.lean`, `P3/TightBoundDefs.lean`,
`P3/VerifyBytesPinnedTight.lean`, `P3/VerifyBytesPinnedKeyedTight.lean`)

* A simulation spends at most the weighted cost of the simulated computation.
* The transcript simulator answers a byte-level query with at most its transcript load plus nine
  coordinate queries.
* The transcript hybrid and the pinned experiment charge the collision terms at the weighted cost.
* The pinned byte-level theorems at `tightBound`, for keys without fixed traces, generated keys
  and imported keys; the comparison with the earlier bound and the bound below `2 ^ 121`.
-/

namespace CertiFri.Audit128.TightBound

/-- info: 'CertiFri.Oracle.OracleComp.queryBound_simulate_of_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.OracleComp.queryBound_simulate_of_cost

/-- info: 'CertiFri.P3.TranscriptSim.queryBound_simStep_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TranscriptSim.queryBound_simStep_load

/-- info: 'CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_cost

/-- info: 'CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost

/-- info: 'CertiFri.P3.ByteLinkPinned.prob_byteExperiment_pinned_le_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLinkPinned.prob_byteExperiment_pinned_le_cost

/-- info: 'CertiFri.P3.VerifyBytesPinnedSound.pinnedTranscriptSimulationCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedSound.pinnedTranscriptSimulationCost

/-- info: 'CertiFri.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCost

/-- info: 'CertiFri.P3.TightBound.tightBound_le_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TightBound.tightBound_le_c

/-- info: 'CertiFri.P3.TightBound.tightBound_le_of_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TightBound.tightBound_le_of_le_pow

/-- info: 'CertiFri.P3.TightBound.tightBound_le_of_le_pow121' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TightBound.tightBound_le_of_le_pow121

/-- info: 'CertiFri.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base_tight

end CertiFri.Audit128.TightBound
