import CryptixProofs.CertiAkita.DirectExtractRepeatTranscript
import CryptixProofs.CertiAkita.DirectExtractRegistryNative
import CryptixProofs.CertiAkita.DirectExtractMeterJoint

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
