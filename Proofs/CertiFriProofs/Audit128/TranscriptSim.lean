import CertiFriProofs.P3.VerifyBytesPinnedSound

/-!
# Axiom pins for the transcript simulator (`Theory/Oracle/Split.lean`, `P3/TranscriptSim.lean`,
`P3/SimMerkle.lean`, `P3/ByteFaithful.lean`, `P3/PinnedSim.lean`)

* Merging coordinate queries into one query of the field-level oracle loses nothing.
* The simulator answers every fresh byte-level query with a uniform digest, from at most
  `G.maxDigests + 10` coordinate queries.
* Merkle answers of the simulator are those of the field-level oracle; the merged oracle has the
  hashers of the ideal model.
* The pinned byte-level check has a query-bounded computation whose accepting runs are accepted
  by the log-strict challenger.
* `PinnedTranscriptSimulation` from the coupling and the walk statements.
-/

namespace CertiFri.Audit128.TranscriptSim

/-- info: 'CertiFri.Oracle.OracleComp.prob_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.OracleComp.prob_merge

/-- info: 'CertiFri.Oracle.OracleComp.Outcome.of_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.OracleComp.Outcome.of_merge

/-- info: 'CertiFri.P3.TranscriptSim.unifFrom_simStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TranscriptSim.unifFrom_simStep

/-- info: 'CertiFri.P3.TranscriptSim.queryBound_simStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TranscriptSim.queryBound_simStep

/-- info: 'CertiFri.P3.TranscriptSim.Reach.merkle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TranscriptSim.Reach.merkle

/-- info: 'CertiFri.P3.TranscriptSim.hashers_mergedOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TranscriptSim.hashers_mergedOracle

/-- info: 'CertiFri.P3.ByteFaithful.exists_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteFaithful.exists_faithful

/-- info: 'CertiFri.P3.PinnedSim.pinnedTranscriptSimulation_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.PinnedSim.pinnedTranscriptSimulation_of

/-- info: 'CertiFri.P3.SimCoupling.couplingFacts_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.SimCoupling.couplingFacts_of_reach

/-- info: 'CertiFri.P3.PinnedWalk.pinned_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.PinnedWalk.pinned_walk

/-- info: 'CertiFri.P3.PinnedWalk.pinnedGrammar_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.PinnedWalk.pinnedGrammar_props

/-- info: 'CertiFri.P3.VerifyBytesPinnedSound.pinnedTranscriptSimulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedSound.pinnedTranscriptSimulation

/-- info: 'CertiFri.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_final

end CertiFri.Audit128.TranscriptSim
