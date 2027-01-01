import CryptixProofs.CertiAkita.DirectTailPinned
import CryptixProofs.CertiAkita.DirectTailScalarHeight

/-! Kernel dependency checks for the third opening and its measured reduction. -/

open Cryptix.CertiAkita.Direct.Tail

/-- info: 'Cryptix.CertiAkita.Direct.Tail.header_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms header_iff

/-- info: 'Cryptix.CertiAkita.Direct.Tail.prior_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prior_inj

/-- info: 'Cryptix.CertiAkita.Direct.Tail.measured' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms measured

/-- info: 'Cryptix.CertiAkita.Direct.Tail.allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms allowance

/-- info: 'Cryptix.CertiAkita.Direct.Tail.commit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commit_eq

/-- info: 'Cryptix.CertiAkita.Direct.Tail.correct_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms correct_iff

/-- info: 'Cryptix.CertiAkita.Direct.Tail.honest_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms honest_action

/-- info: 'Cryptix.CertiAkita.Direct.Tail.honest_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms honest_contract

/-- info: 'Cryptix.CertiAkita.Direct.Tail.sampledResponse_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampledResponse_bound

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sum.false_batch_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sum.false_batch_le

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sum.weak_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sum.weak_recovery

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Sum.bands_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sum.bands_bound

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.run_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.run_blake

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.prefix_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.prefix_congr

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.joint

/-- info: 'Cryptix.CertiAkita.Direct.Tail.parsed_tape_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parsed_tape_counts

/-- info: 'Cryptix.CertiAkita.Direct.Tail.evaluate_cached_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evaluate_cached_blake

/-- info: 'Cryptix.CertiAkita.Direct.Tail.commit_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commit_full

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.scope

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.done_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.done_shape

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.Route.bad_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.Route.bad_bytes

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.Route.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.Route.measured

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.Route.binding_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.Route.binding_seen

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.Comparison.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.Comparison.covers

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.router_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.router_cost

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.Comparison.Decoder.resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.Comparison.Decoder.resources

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.Route.metered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.Route.metered

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.Route.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.Route.transfer

/-- info: 'Cryptix.CertiAkita.Direct.Tail.Replay.Route.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replay.Route.pinned
