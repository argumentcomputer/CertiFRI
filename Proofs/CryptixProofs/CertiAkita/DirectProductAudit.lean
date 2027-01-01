import CryptixProofs.CertiAkita.DirectProductMeter

/-! Axiom audit for the two physical product arguments and their measured recovery bound. -/

open Cryptix.CertiAkita.Direct

/-- info: 'Cryptix.CertiAkita.Direct.Product.power_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.power_at

/-- info: 'Cryptix.CertiAkita.Direct.Product.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.table

/-- info: 'Cryptix.CertiAkita.Direct.Product.grid_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.grid_at

/-- info: 'Cryptix.CertiAkita.Direct.Product.rotate_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.rotate_at

/-- info: 'Cryptix.CertiAkita.Direct.Product.response_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.response_degree

/-- info: 'Cryptix.CertiAkita.Direct.Product.shifted_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.shifted_degree

/-- info: 'Cryptix.CertiAkita.Direct.Product.suffix_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.suffix_degree

/-- info: 'Cryptix.CertiAkita.Direct.Product.weights_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.weights_first

/-- info: 'Cryptix.CertiAkita.Direct.Product.weights_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.weights_second

/-- info: 'Cryptix.CertiAkita.Direct.Product.upper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.upper_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Instance.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Instance.low

/-- info: 'Cryptix.CertiAkita.Direct.Product.Instance.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Instance.extract

/-- info: 'Cryptix.CertiAkita.Direct.Product.Instance.false_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Instance.false_batch

/-- info: 'Cryptix.CertiAkita.Direct.Product.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.recover

/-- info: 'Cryptix.CertiAkita.Direct.Product.prior_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.prior_unique

/-- info: 'Cryptix.CertiAkita.Direct.Product.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.cost

/-- info: 'Cryptix.CertiAkita.Direct.Product.clean_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.clean_pass

/-- info: 'Cryptix.CertiAkita.Direct.Product.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.joint

/-- info: 'Cryptix.CertiAkita.Direct.Product.execute_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.execute_blake

/-- info: 'Cryptix.CertiAkita.Direct.Product.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.chain

/-- info: 'Cryptix.CertiAkita.Direct.Product.native_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.native_iff

/-- info: 'Cryptix.CertiAkita.Direct.Product.native_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.native_reduction

/-- info: 'Cryptix.CertiAkita.Direct.Product.Readout.conflict_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Readout.conflict_at

/-- info: 'Cryptix.CertiAkita.Direct.Product.Readout.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Readout.measured

/-- info: 'Cryptix.CertiAkita.Direct.Product.Readout.concrete_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Readout.concrete_event

/-- info: 'Cryptix.CertiAkita.Direct.Product.Readout.native_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Readout.native_recovery

/-- info: 'Cryptix.CertiAkita.Direct.Product.Readout.predicted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Readout.predicted

/-- info: 'Cryptix.CertiAkita.Direct.Product.Readout.transported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Readout.transported

/-- info: 'Cryptix.CertiAkita.Direct.Product.metered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.metered

/-- info: 'Cryptix.CertiAkita.Direct.Product.counts' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.counts
