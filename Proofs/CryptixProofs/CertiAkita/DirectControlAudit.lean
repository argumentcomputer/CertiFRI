import CryptixProofs.CertiAkita.DirectControlMetered
import CryptixProofs.CertiAkita.DirectControlPinned
import CryptixProofs.CertiAkita.DirectControlPrice
import CryptixProofs.CertiAkita.DirectControlSupport

/-! Kernel dependency checks for the measured retry controller and its cost bounds. -/

/-- info: 'Cryptix.CertiAkita.Direct.Control.Serial.output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Serial.output

/-- info: 'Cryptix.CertiAkita.Direct.Control.Serial.expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Serial.expectation

/-- info: 'Cryptix.CertiAkita.Direct.Control.Serial.tape_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Serial.tape_exact

/-- info: 'Cryptix.CertiAkita.Direct.Control.Serial.composed_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Serial.composed_cost

/-- info: 'Cryptix.CertiAkita.Direct.Control.Serial.composed_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Serial.composed_width

/-- info: 'Cryptix.CertiAkita.Direct.Control.Can.thenDo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Can.thenDo

/-- info: 'Cryptix.CertiAkita.Direct.Control.can_oracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.can_oracle

/-- info: 'Cryptix.CertiAkita.Direct.Control.uniform_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.uniform_mass

/-- info: 'Cryptix.CertiAkita.Direct.Control.uniform_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.uniform_length

/-- info: 'Cryptix.CertiAkita.Direct.Control.Support.circuit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Support.circuit_bound

/-- info: 'Cryptix.CertiAkita.Direct.Control.Support.digest_projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Support.digest_projected

/-- info: 'Cryptix.CertiAkita.Direct.Control.Support.uniform_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Support.uniform_minimal

/-- info: 'Cryptix.CertiAkita.Direct.Control.redirect_expect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.redirect_expect

/-- info: 'Cryptix.CertiAkita.Direct.Control.redirect_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.redirect_length

/-- info: 'Cryptix.CertiAkita.Direct.Control.can_issue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.can_issue

/-- info: 'Cryptix.CertiAkita.Direct.Control.step_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.step_eq

/-- info: 'Cryptix.CertiAkita.Direct.Control.wait_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.wait_eq

/-- info: 'Cryptix.CertiAkita.Direct.Control.Loop.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Loop.hit

/-- info: 'Cryptix.CertiAkita.Direct.Control.Loop.fixed_avg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Loop.fixed_avg

/-- info: 'Cryptix.CertiAkita.Direct.Control.split_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.split_family

/-- info: 'Cryptix.CertiAkita.Direct.Control.compile_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.compile_exact

/-- info: 'Cryptix.CertiAkita.Direct.Control.pinned_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.pinned_recovery

/-- info: 'Cryptix.CertiAkita.Direct.Control.both_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.both_available

/-- info: 'Cryptix.CertiAkita.Direct.Control.Tapes.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Tapes.success

/-- info: 'Cryptix.CertiAkita.Direct.Control.Tapes.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Tapes.normalized

/-- info: 'Cryptix.CertiAkita.Direct.Control.Controller.reports_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Controller.reports_law

/-- info: 'Cryptix.CertiAkita.Direct.Control.Controller.produced_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Controller.produced_short

/-- info: 'Cryptix.CertiAkita.Direct.Control.Controller.produced_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Controller.produced_exact

/-- info: 'Cryptix.CertiAkita.Direct.Control.Controller.produced_one_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Controller.produced_one_extra

/-- info: 'Cryptix.CertiAkita.Direct.Control.Controller.exhaustion_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Controller.exhaustion_bound

/-- info: 'Cryptix.CertiAkita.Direct.Control.Controller.produced_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Controller.produced_mono

/-- info: 'Cryptix.CertiAkita.Direct.Control.Tapes.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Tapes.event

/-- info: 'Cryptix.CertiAkita.Direct.Control.Tapes.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Tapes.charge

/-- info: 'Cryptix.CertiAkita.Direct.Control.Rows.score_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Rows.score_iff

/-- info: 'Cryptix.CertiAkita.Direct.Control.Rows.representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Rows.representable

/-- info: 'Cryptix.CertiAkita.Direct.Control.Tapes.row_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Tapes.row_price

/-- info: 'Cryptix.CertiAkita.Direct.Control.Digest.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Digest.correct

/-- info: 'Cryptix.CertiAkita.Direct.Control.Digest.trace_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Digest.trace_witness

/-- info: 'Cryptix.CertiAkita.Direct.Control.Digest.queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Digest.queries

/-- info: 'Cryptix.CertiAkita.Direct.Control.Recording.collision_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Recording.collision_bound

/-- info: 'Cryptix.CertiAkita.Direct.Control.Digest.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Digest.price

/-- info: 'Cryptix.CertiAkita.Direct.Control.Tapes.digest_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Tapes.digest_price

/-- info: 'Cryptix.CertiAkita.Direct.Control.Tapes.recovery_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Tapes.recovery_price

/-- info: 'Cryptix.CertiAkita.Direct.Control.recording_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.recording_price

/-- info: 'Cryptix.CertiAkita.Direct.Control.Tapes.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Tapes.priced

/-- info: 'Cryptix.CertiAkita.Direct.Control.Tapes.metered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.Tapes.metered

/-- info: 'Cryptix.CertiAkita.Direct.Control.pinned_metered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Direct.Control.pinned_metered
