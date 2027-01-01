import CryptixProofs.CertiAkita.DirectCommit
import CryptixProofs.CertiAkita.DirectMLE
import CryptixProofs.CertiAkita.DirectReductionExact

/-! Public direct Aiur proof dependencies, through the pending successor only. -/

open Cryptix.CertiAkita.Direct

/-- info: 'Cryptix.CertiAkita.Direct.leaf_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf_exact

/-- info: 'Cryptix.CertiAkita.Direct.aggregate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_exact

/-- info: 'Cryptix.CertiAkita.Direct.union_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms union_exact

/-- info: 'Cryptix.CertiAkita.Direct.readV1_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readV1_iff

/-- info: 'Cryptix.CertiAkita.Direct.derive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms derive_iff

/-- info: 'Cryptix.CertiAkita.Direct.commitment_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commitment_binding

/-- info: 'Cryptix.CertiAkita.Direct.derived_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms derived_receipt

/-- info: 'Cryptix.CertiAkita.Direct.MLE.derived_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MLE.derived_value

/-- info: 'Cryptix.CertiAkita.Direct.Reduction.shape' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Reduction.shape

/-- info: 'Cryptix.CertiAkita.Direct.Reduction.draw_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Reduction.draw_exact

/-- info: 'Cryptix.CertiAkita.Direct.Reduction.range_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Reduction.range_exact

/-- info: 'Cryptix.CertiAkita.Direct.Reduction.endpoint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Reduction.endpoint_exact

/-- info: 'Cryptix.CertiAkita.Direct.Reduction.checkEnv_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Reduction.checkEnv_exact
