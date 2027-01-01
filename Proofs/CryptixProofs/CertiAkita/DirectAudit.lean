import CryptixProofs.CertiAkita.DirectCommit
import CryptixProofs.CertiAkita.DirectMLE
import CryptixProofs.CertiAkita.DirectTerminalBudget

/-! Public direct Aiur proof dependencies, through the second pending evaluation. -/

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

/-- info: 'Cryptix.CertiAkita.Direct.Second.geometry' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Second.geometry

/-- info: 'Cryptix.CertiAkita.Direct.Second.schedule' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Second.schedule

/-- info: 'Cryptix.CertiAkita.Direct.Second.signed_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Second.signed_lane

/-- info: 'Cryptix.CertiAkita.Direct.Second.honest_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Second.honest_height

/-- info: 'Cryptix.CertiAkita.Direct.Second.five_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Second.five_limbs

/-- info: 'Cryptix.CertiAkita.Direct.Second.replay_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Second.replay_exact

/-- info: 'Cryptix.CertiAkita.Direct.Second.checkEnv_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Second.checkEnv_exact

/-- info: 'Cryptix.CertiAkita.Direct.Budget.measured' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Budget.measured

/-- info: 'Cryptix.CertiAkita.Direct.Budget.allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Budget.allowance

/-- info: 'Cryptix.CertiAkita.Direct.Budget.a_blocks' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Budget.a_blocks

/-- info: 'Cryptix.CertiAkita.Direct.Budget.a27_same' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Budget.a27_same

/-- info: 'Cryptix.CertiAkita.Direct.Budget.c_blocks' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Budget.c_blocks

/-- info: 'Cryptix.CertiAkita.Direct.Budget.immediate' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Budget.immediate

/-- info: 'Cryptix.CertiAkita.Direct.Budget.one_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Budget.one_step

/-- info: 'Cryptix.CertiAkita.Direct.Budget.terminal_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Budget.terminal_bits

/-- info: 'Cryptix.CertiAkita.Direct.Budget.dense_over_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Budget.dense_over_cap

/-- info: 'Cryptix.CertiAkita.Direct.Budget.terminal_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Budget.terminal_limit
