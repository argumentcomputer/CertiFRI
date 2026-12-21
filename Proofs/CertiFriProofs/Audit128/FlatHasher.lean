import CertiFriProofs.P3.ByteLinkPinned

/-!
# Axiom pins for the ideal model of the folding-round hasher

The ideal model hashes a row of extension elements as the base coordinates of its entries, as the
byte-level hasher does:

* the compiled protocol hashes a folding-round row as the coordinates of its values and reads the
  values back (`Compiled.entryDec_encRow_getD`);
* the field model's coordinates are nonempty (`FieldModel.leafWidth_pos`), and the hasher of the
  folding rounds hashes the coordinates in `K` of the values of a row (`friHasher_eq`);
* the Merkle check and the restoration of pruned paths for that hasher are those of the model
  hasher on coordinate rows against widened dimensions (`Checks.verifyOpenings_friHasher`,
  `verifyOpenings_flatMap`, `restorePaths_friHasher`, `Checks.commitDims_modelParams`).

And the relabelling of the queries of an oracle computation, which preserves probabilities
(`OracleComp.prob_mapQueries`, `Theory/Oracle/Relabel.lean`).
-/

namespace CertiFri.Audit128.FlatHasher

/-- info: 'CertiFri.Compiled.entryDec_encRow_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Compiled.entryDec_encRow_getD

/-- info: 'CertiFri.Exec.FieldModel.leafWidth_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.FieldModel.leafWidth_pos

/-- info: 'CertiFri.Exec.friHasher_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.friHasher_eq

/-- info: 'CertiFri.Exec.verifyOpenings_flatMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.verifyOpenings_flatMap

/-- info: 'CertiFri.Exec.Checks.verifyOpenings_friHasher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Checks.verifyOpenings_friHasher

/-- info: 'CertiFri.Exec.Checks.commitDims_modelParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Checks.commitDims_modelParams

/-- info: 'CertiFri.Exec.Stark.restorePaths_friHasher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.restorePaths_friHasher

/-- info: 'CertiFri.Oracle.OracleComp.prob_mapQueries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Oracle.OracleComp.prob_mapQueries

end CertiFri.Audit128.FlatHasher
