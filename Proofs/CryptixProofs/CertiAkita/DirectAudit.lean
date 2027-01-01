import CryptixProofs.CertiAkita.DirectSequenceNative
import CryptixProofs.CertiAkita.DirectCommit
import CryptixProofs.CertiAkita.DirectMLE
import CryptixProofs.CertiAkita.DirectTraceBudget
import CryptixProofs.CertiAkita.DirectTraceHonest

/-! Public direct Aiur proof dependencies, through the pending packed evaluation. -/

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

/-- info: 'Cryptix.CertiAkita.Direct.Budget.Dense.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Budget.Dense.lower_bound

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.original_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.original_block

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.two_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.two_endpoints

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.honest_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.honest_degree

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.honest_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.honest_eval

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.sent_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.sent_endpoints

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.Ticket.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.Ticket.recover

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.Ticket.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.Ticket.rate

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.rejection_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.rejection_rate

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.complete

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.joint

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.transition

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.checkEnv_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.checkEnv_exact

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.exact_value_or_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.exact_value_or_mark

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.allowance

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.Budget.example_gate' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.Budget.example_gate

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.Budget.remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.Budget.remaining

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.Budget.best20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.Budget.best20

/-- info: 'Cryptix.CertiAkita.Direct.TraceLine.Budget.need_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TraceLine.Budget.need_change

/-- info: 'Cryptix.CertiAkita.Direct.DigitCheck.frame_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DigitCheck.frame_inj

/-- info: 'Cryptix.CertiAkita.Direct.DigitCheck.addr_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DigitCheck.addr_inj

/-- info: 'Cryptix.CertiAkita.Direct.DigitCheck.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DigitCheck.cost

/-- info: 'Cryptix.CertiAkita.Direct.DigitCheck.reduce_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DigitCheck.reduce_blake

/-- info: 'Cryptix.CertiAkita.Direct.DigitCheck.clear_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DigitCheck.clear_iff

/-- info: 'Cryptix.CertiAkita.Direct.DigitCheck.clean_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DigitCheck.clean_run

/-- info: 'Cryptix.CertiAkita.Direct.DigitCheck.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DigitCheck.joint

/-- info: 'Cryptix.CertiAkita.Direct.Native.context_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Native.context_inj

/-- info: 'Cryptix.CertiAkita.Direct.Native.input_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Native.input_exact

/-- info: 'Cryptix.CertiAkita.Direct.Native.root_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Native.root_room

/-- info: 'Cryptix.CertiAkita.Direct.Sequential.execute_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sequential.execute_blake

/-- info: 'Cryptix.CertiAkita.Direct.Sequential.select_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sequential.select_stable

/-- info: 'Cryptix.CertiAkita.Direct.Sequential.line_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sequential.line_stable

/-- info: 'Cryptix.CertiAkita.Direct.Sequential.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sequential.joint

/-- info: 'Cryptix.CertiAkita.Direct.Sequential.reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sequential.reduction

/-- info: 'Cryptix.CertiAkita.Direct.Sequential.checkEnv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sequential.checkEnv_iff

/-- info: 'Cryptix.CertiAkita.Direct.Sequential.scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sequential.scope

/-- info: 'Cryptix.CertiAkita.Direct.Sequential.native_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sequential.native_reduction
