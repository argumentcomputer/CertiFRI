import CryptixProofs.CertiAkita.DirectExtractTreeReach
import CryptixProofs.CertiAkita.DirectExtractAttemptsNative
import CryptixProofs.CertiAkita.DirectExtractDisturbanceBranches

/-! Checked extraction lemmas and conditional bounds for direct p275². -/

open Cryptix.CertiAkita

/-- info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.Shared.site_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.ShellAdvantage.Shared.site_lower

/-- info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.Shared.capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.ShellAdvantage.Shared.capped

/-- info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.Shared.calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.ShellAdvantage.Shared.calibrated

/-- info: 'Cryptix.CertiAkita.Direct.Extract.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.finite

/-- info: 'Cryptix.CertiAkita.Direct.Extract.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.selected

/-- info: 'Cryptix.CertiAkita.Direct.Extract.adaptive_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.adaptive_cap

/-- info: 'Cryptix.CertiAkita.Direct.Extract.calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.calibrated

/-- info: 'Cryptix.CertiAkita.Direct.Extract.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.support

/-- info: 'Cryptix.CertiAkita.Direct.Extract.law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.law

/-- info: 'Cryptix.CertiAkita.Direct.ExtractRegistry.Samples.loss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractRegistry.Samples.loss_le

/-- info: 'Cryptix.CertiAkita.Direct.ExtractRegistry.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractRegistry.binding

/-- info: 'Cryptix.CertiAkita.Direct.ExtractRegistry.Trial.disputed_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractRegistry.Trial.disputed_reduction

/-- info: 'Cryptix.CertiAkita.Direct.ExtractRegistry.Trial.source_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractRegistry.Trial.source_recovery

/-- info: 'Cryptix.CertiAkita.Direct.ExtractRegistry.Trial.native_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractRegistry.Trial.native_recovery

/-- info: 'Cryptix.CertiAkita.Direct.ExtractMeter.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractMeter.encode_injective

/-- info: 'Cryptix.CertiAkita.Direct.ExtractMeter.trial_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractMeter.trial_eq

/-- info: 'Cryptix.CertiAkita.Direct.ExtractMeter.both_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractMeter.both_calls

/-- info: 'Cryptix.CertiAkita.Direct.ExtractMeter.both_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractMeter.both_time

/-- info: 'Cryptix.CertiAkita.Direct.ExtractMeter.bill_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractMeter.bill_calls

/-- info: 'Cryptix.CertiAkita.Direct.ExtractMeter.charged_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractMeter.charged_trace

/-- info: 'Cryptix.CertiAkita.Direct.ExtractMeter.native_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractMeter.native_bound

/-- info: 'Cryptix.CertiAkita.Direct.Extract.Tree.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.Tree.disjoint

/-- info: 'Cryptix.CertiAkita.Direct.Extract.Tree.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.Tree.full

/-- info: 'Cryptix.CertiAkita.Direct.Extract.Tree.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.Tree.retained

/-- info: 'Cryptix.CertiAkita.Direct.Extract.Tree.calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.Tree.calibrated

/-- info: 'Cryptix.CertiAkita.Direct.Extract.Tree.calibrated_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.Tree.calibrated_runs

/-- info: 'Cryptix.CertiAkita.Direct.Extract.Tree.branch_tape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.Tree.branch_tape

/-- info: 'Cryptix.CertiAkita.Direct.Extract.Tree.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.Tree.history

/-- info: 'Cryptix.CertiAkita.Direct.Extract.Tree.missed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.Tree.missed

/-- info: 'Cryptix.CertiAkita.Direct.Extract.Tree.transcripts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Extract.Tree.transcripts

/-- info: 'Cryptix.CertiAkita.Direct.ExtractRegistry.Observation.joint_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractRegistry.Observation.joint_probability

/-- info: 'Cryptix.CertiAkita.Direct.ExtractRegistry.Observation.two_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractRegistry.Observation.two_tail_bound

/-- info: 'Cryptix.CertiAkita.Direct.ExtractRegistry.Observation.suffix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractRegistry.Observation.suffix_bound

/-- info: 'Cryptix.CertiAkita.Direct.ExtractRegistry.Observation.Plan.branch_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractRegistry.Observation.Plan.branch_recovery

/-- info: 'Cryptix.CertiAkita.Direct.ExtractRegistry.Observation.Plan.suffix_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.ExtractRegistry.Observation.Plan.suffix_recovery

/-- info: 'Cryptix.CertiAkita.Direct.Attempts.collected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Attempts.collected_eq

/-- info: 'Cryptix.CertiAkita.Direct.Attempts.exact_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Attempts.exact_calls

/-- info: 'Cryptix.CertiAkita.Direct.Attempts.with_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Attempts.with_prefix

/-- info: 'Cryptix.CertiAkita.Direct.Attempts.stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Attempts.stopped

/-- info: 'Cryptix.CertiAkita.Direct.Attempts.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Attempts.charged

/-- info: 'Cryptix.CertiAkita.Direct.Attempts.Selector.chosen_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Attempts.Selector.chosen_calls

/-- info: 'Cryptix.CertiAkita.Direct.Attempts.Selector.native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direct.Attempts.Selector.native
