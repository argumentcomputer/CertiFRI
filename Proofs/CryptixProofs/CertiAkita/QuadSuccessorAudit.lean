import CryptixProofs.CertiAkita.QuadSuccessorRangeSecurity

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
