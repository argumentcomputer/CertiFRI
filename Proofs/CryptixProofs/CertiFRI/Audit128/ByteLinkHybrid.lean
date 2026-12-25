import CryptixProofs.CertiFRI.P3.ByteLinkPinned

/-!
# Axiom pins for the transcript hybrid (`Theory/Oracle/Simulate.lean`,
`P3/ByteLinkHybrid.lean`, `P3/ByteQueriesPinned.lean`, `P3/ByteLinkPinned.lean`)

* Simulation: a stateful simulation that answers like a lazily sampled random oracle preserves
  probabilities, and bounds an event of a simulated experiment by an event after it plus the bad
  events of the two logs.
* Bad events: a byte-level log is bad (a collision of digests, or a transcript query placed on a
  digest before it was an answer) with probability at most `n (n - 1) / 2 ^ 256`; a field-level
  log is bad (a collision of digests, or the initial sponge state) with probability at most
  `n (n + 1) / (2 · |D|)`.
* The hybrid: the byte-level experiment against the field-level experiment of a transcript
  simulator, with loss `hybridLoss`, and the three byte links (binary, multi-arity, pinned) from
  transcript simulators.
* Query count of the pinned byte-level check.
* The pinned byte-level soundness statement from a transcript simulator.

`ByteLinkHybrid.TranscriptSimulation`, `ByteLinkHybrid.TranscriptSimulationMultiArity` and
`ByteLinkPinned.PinnedTranscriptSimulation` are definitions, not theorems, and are not pinned;
the statements that use them are implications from them.
-/

namespace Cryptix.CertiFRI.Audit128.ByteLinkHybrid

/-- info: 'Cryptix.CertiFRI.Oracle.OracleComp.prob_simulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.OracleComp.prob_simulate

/-- info: 'Cryptix.CertiFRI.Oracle.OracleComp.prob_le_of_simulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.OracleComp.prob_le_of_simulation

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_transcriptBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_transcriptBad_le

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_spongeBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_spongeBad_le

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator

/--
info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.byteLinkObligation_of_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.byteLinkObligation_of_simulation

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.byteLinkObligationMultiArity_of_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.byteLinkObligationMultiArity_of_simulation

/-- info: 'Cryptix.CertiFRI.P3.ByteQueries.qc_verifyBatchPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteQueries.qc_verifyBatchPinned

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedQueryCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedQueryCount

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkPinned.byteLinkObligationPinned_of_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkPinned.byteLinkObligationPinned_of_simulation

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkPinned.verifyBytesPinned_soundness_v6_569_of_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkPinned.verifyBytesPinned_soundness_v6_569_of_simulation

end Cryptix.CertiFRI.Audit128.ByteLinkHybrid
