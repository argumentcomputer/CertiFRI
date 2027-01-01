import CryptixProofs.CertiAkita.DirectForkRuntime
import CryptixProofs.CertiAkita.DirectForkSourceSupport

/-! Kernel dependency locks for constructive signed-response recovery. -/

/-- info: 'Cryptix.CertiAkita.Direct.Fork.inverse_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.inverse_total

/-- info: 'Cryptix.CertiAkita.Direct.Fork.inverse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.inverse_iff

/-- info: 'Cryptix.CertiAkita.Direct.Fork.inverse_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.inverse_self

/-- info: 'Cryptix.CertiAkita.Direct.Fork.divide_row_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.divide_row_eq

/-- info: 'Cryptix.CertiAkita.Direct.Fork.characterized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.characterized

/-- info: 'Cryptix.CertiAkita.Direct.Fork.recover_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.recover_unique

/-- info: 'Cryptix.CertiAkita.Direct.Fork.collect_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.collect_exact

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Neighbors.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Neighbors.total

/-- info: 'Cryptix.CertiAkita.Direct.Fork.carried_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.carried_iff

/-- info: 'Cryptix.CertiAkita.Direct.Fork.image_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.image_exact

/-- info: 'Cryptix.CertiAkita.Direct.Fork.partial_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.partial_exact

/-- info: 'Cryptix.CertiAkita.Direct.Fork.normal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.normal_iff

/-- info: 'Cryptix.CertiAkita.Direct.Fork.normal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.normal_exact

/-- info: 'Cryptix.CertiAkita.Direct.Fork.image_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.image_commit

/-- info: 'Cryptix.CertiAkita.Direct.Fork.initial_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.initial_supported

/-- info: 'Cryptix.CertiAkita.Direct.Fork.second_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.second_supported

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.third_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.third_sound

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.unavailable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.unavailable_iff

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.Observed.neighbor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.Observed.neighbor

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.deliver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.deliver

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.complete_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.complete_blake

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.admission_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.admission_iff

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.admission_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.admission_bytes

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.admission_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.admission_length

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.selected_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.selected_positive

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.active_seeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.active_seeds

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.transfer_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.transfer_joint

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.conditioned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.conditioned

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.Transfer.delivery_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.Transfer.delivery_cost

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.bad_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.bad_bound

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.Budget.corrected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.Budget.corrected_eq

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.Budget.corrected_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.Budget.corrected_mass

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.Budget.cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.Budget.cost_eq

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.Budget.marginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.Budget.marginal

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.Budget.paths_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.Budget.paths_budget

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.Budget.selected_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.Budget.selected_budget

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.controlled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.controlled

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.passing_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.passing_family

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.pinned_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.pinned_recovery

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.bounded_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.bounded_queries

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.program_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.program_exact

/-- info: 'Cryptix.CertiAkita.Direct.Fork.Tail.pinned_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Fork.Tail.pinned_history
