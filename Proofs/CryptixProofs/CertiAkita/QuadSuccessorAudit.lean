import CryptixProofs.CertiAkita.QuadSuccessorBudget

/-! Axiom checks for the private successor and its one-oracle reduction. -/

open Cryptix.CertiAkita.QuadSuccessor

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.geometry' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms geometry

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.pack_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pack_size

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.pack_unpack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pack_unpack

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.unpack_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unpack_pack

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.read_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_iff

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.read_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_padded

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.balanced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms balanced_iff

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.sum3_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum3_bound

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.encodeZ_recompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodeZ_recompose

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certified

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms difference

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Path.canonical_eqns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.canonical_eqns

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Path.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Path.binding

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.decodeE_opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeE_opening

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.decodeT_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeT_source

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.alternatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms alternatives

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Anchored.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Anchored.fixed

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Game.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Game.split

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Game.explicit_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Game.explicit_reduction

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Next.commit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Next.commit_iff

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Next.block_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Next.block_at

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Next.binding_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Next.binding_bytes

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Next.Opens.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Next.Opens.binding

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Next.honest_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Next.honest_commit

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Plan.counts' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Plan.counts

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Plan.too_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Plan.too_large

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Plan.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Plan.rejected

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Nibble.balanced_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nibble.balanced_project

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Nibble.admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nibble.admits_iff

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Nibble.live_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nibble.live_iff

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Nibble.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nibble.locate

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Nibble.Probes.reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nibble.Probes.reduction

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Game.range_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Game.range_reduction

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.shape

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.compact_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.compact_expand

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.expand_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.expand_compact

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.valid_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.valid_clear

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.binding_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.binding_bytes

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.honest

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.parse_iff

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.address_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.address_inj

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.request_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.request_blake

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.joint_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.joint_bound

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Experiment.explicit_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Experiment.explicit_reduction

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum.at_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.RangeSum.at_bits

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.RangeSum.initial

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum.round_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.RangeSum.round_degree

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum.marked_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.RangeSum.marked_rate

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum.addr_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.RangeSum.addr_inj

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum.run_verification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.RangeSum.run_verification

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum.clean_verification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.RangeSum.clean_verification

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.RangeSum.joint

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum.Game.explicit_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.RangeSum.Game.explicit_reduction

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum.received' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.RangeSum.received

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.Instance.holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.Instance.holds_iff

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.Instance.batch_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.Instance.batch_affine

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.Instance.poly_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.Instance.poly_zero

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.Instance.false_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.Instance.false_batch

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.Instance.public_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.Instance.public_eval

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.transpose_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.transpose_dot

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.transpose_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.transpose_step

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.clean_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.clean_pass

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.joint

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.Game.reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.Game.reduction

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.ticket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.ticket

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.play_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.play_blake

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion.concrete_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Fusion.concrete_iff

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Transport.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transport.paired

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Transport.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transport.correct

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Transport.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transport.replay

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Budget.repeated_range_over_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Budget.repeated_range_over_cap

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Budget.compact_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Budget.compact_room

/-- info: 'Cryptix.CertiAkita.QuadSuccessor.Radix16.Budget.product_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Radix16.Budget.product_blocks
