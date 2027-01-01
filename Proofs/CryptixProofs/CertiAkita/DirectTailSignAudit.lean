import CryptixProofs.CertiAkita.DirectTailCheckFinal

/-! Kernel dependencies of the signed fold and the private readout test. -/

open Cryptix.CertiAkita.Direct.Tail

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Rows.system_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rows.system_iff

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Rows.decoded_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rows.decoded_image

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Rows.decoded_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rows.decoded_partial

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Rows.response_or_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rows.response_or_dispute

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Rows.pathF_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rows.pathF_compare

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Rows.pathH_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rows.pathH_compare

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.bad_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.bad_bound

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.prefix_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.prefix_stable

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.Witness.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.Witness.resolve

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.Selection.measured_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.Selection.measured_overlap

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.router_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.router_cost

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.stream_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.stream_exact

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.verifyRow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.verifyRow_iff

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.normalized_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.normalized_iff

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.one_run_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.one_run_live

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.two_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.two_run

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.two_primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.two_primary

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.one_bill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.one_bill

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.two_bill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.two_bill

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.classified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.classified

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.fresh_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.fresh_le

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.priced_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.priced_cover

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sign.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sign.pinned

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.selected

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.weak_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.weak_tail

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.rowSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.rowSum_eq

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.carry_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.carry_iff

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.initial_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.initial_iff

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.third_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.third_iff

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.cover

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.audit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.audit_eq

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.failed_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.failed_blake

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.pinned

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.final_disturbance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.final_disturbance

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Check.after_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Check.after_queries
