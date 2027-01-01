import CryptixProofs.CertiAkita.DirectPairSound

/-! Kernel dependency checks for measured pair comparisons, evidence and resource bounds. -/

open Cryptix.CertiAkita.Direct.Product.Physical

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.bank_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.bank_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.bank_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.bank_hit

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.first_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.first_cache

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.verify_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.verify_cache

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.request_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.request_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.carry_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.carry_exact

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.replay_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.replay_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.replay_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.replay_exact

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.cached_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.cached_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.cached_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.cached_exact

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.honest_cache₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.honest_cache₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.honest_cache₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.honest_cache₂

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.compare_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.compare_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.shared_prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.shared_prior

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.setup_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.setup_ok

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.digit_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.digit_hit

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.initial_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.initial_hit

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.carried_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.carried_hit

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Selector.Implementation.toggle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Selector.Implementation.toggle_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Selector.Implementation.execute_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Selector.Implementation.execute_unitary

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Selector.Implementation.second_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Selector.Implementation.second_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Job.models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Job.models

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pairCost_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pairCost_calls

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pairCost_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pairCost_time

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pairCost_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pairCost_width

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pairRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pairRun_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.covered

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Run.digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Run.digit

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Run.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Run.signed

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Run.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Run.upper

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.digit_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.digit_time

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.lane_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.lane_time

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pinned_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pinned_runs

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.initial_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.initial_bad

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.child_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.child_bad

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.initial_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.initial_hash

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.child_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.child_hash

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.profile_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.profile_target

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.outputs_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.outputs_score

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.outputs_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.outputs_length

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.outputs_per_job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.outputs_per_job

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.source_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.source_score

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.carried_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.carried_score

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.checkShape_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.checkShape_iff

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.checkHash_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.checkHash_iff

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Check.centered_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Check.centered_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Check.row_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Check.row_iff

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.check_iff

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pick_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pick_iff

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pickPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pickPinned_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.witnessFormat_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.witnessFormat_width

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.witness_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.witness_representable

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.witness_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.witness_outputs

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.witness_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.witness_index

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Wire.sourceOutputs_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Wire.sourceOutputs_covered

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Wire.carriedOutputs_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Wire.carriedOutputs_covered

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.wire_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.wire_injective

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.submit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.submit_exact

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.submit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.submit_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.submit_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.submit_fits

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.auditRows_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.auditRows_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.auditOne_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.auditOne_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.scan

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.scan_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.scan_cap

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.auditOne_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.auditOne_code

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Run.winner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Run.winner

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Run.single_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Run.single_le

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pinned_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pinned_outputs

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.energy_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.delta_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.delta_action

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.kernel_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.kernel_of_row

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.normalized

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.row_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.row_of_kernel

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.solved_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.solved_iff

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Engine.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Engine.calls

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Engine.Computed.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Engine.Computed.charged

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Engine.Computed.probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Engine.Computed.probability

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Solo.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Solo.calls

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Solo.Computed.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Solo.Computed.charged

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Solo.Computed.probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Solo.Computed.probability

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Programs.reservations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Programs.reservations

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pinned_metered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pinned_metered

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Overlap.cs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Overlap.cs

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Overlap.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Overlap.bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Overlap.spread_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Overlap.spread_le

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Overlap.average_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Overlap.average_le

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Run.spread_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Run.spread_le

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pinned_scored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pinned_scored

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pinned_resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pinned_resources

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pinned_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pinned_transport

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pinned_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pinned_terminal

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Games.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Games.one

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Games.digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Games.digit

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Games.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Games.signed

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.job_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.job_limit

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pinned_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pinned_sound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pinned_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pinned_cutoff

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.digit_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.digit_agree

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.lane_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.lane_agree

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.digit_ticks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.digit_ticks

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.lane_ticks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.lane_ticks

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Mask.digits_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Mask.digits_correct

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Mask.lanes_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Mask.lanes_correct

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pickBy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pickBy

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.pick

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.check

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.checkWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.checkWith

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.wire_of_chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.wire_of_chosen

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.audit_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.audit_kernel

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.digit_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.digit_kernel

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Programs.pair_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Programs.pair_queries

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Overlap.average_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Overlap.average_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Pair.Games.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.Games.union
