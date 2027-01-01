import CryptixProofs.CertiAkita.DirectSignedSound

/-! Kernel dependency checks for the measured signed-fold reduction. -/

open Cryptix.CertiAkita.Direct

/-- info: 'Cryptix.CertiAkita.Direct.Product.actual_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.actual_lane

/-- info: 'Cryptix.CertiAkita.Direct.Product.first_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.first_blake

/-- info: 'Cryptix.CertiAkita.Direct.Product.second_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.second_blake

/-- info: 'Cryptix.CertiAkita.Direct.Product.execute_blake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.execute_blake

/-- info: 'Cryptix.CertiAkita.Direct.Product.native_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.native_iff

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.totalZ₁_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.totalZ₁_at

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.totalZ₂_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.totalZ₂_at

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.signedZ₁_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.signedZ₁_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.signedZ₂_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.signedZ₂_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.signedAction₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.signedAction₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.signedAction₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.signedAction₂

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.honest₁_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.honest₁_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.honest₂_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.honest₂_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.honest_or_conflict₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.honest_or_conflict₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.honest_or_conflict₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.honest_or_conflict₂

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.imageTotal₁_lanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.imageTotal₁_lanes

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.imageTotal₂_lanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.imageTotal₂_lanes

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.decodedT₁_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.decodedT₁_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.decodedT₂_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.decodedT₂_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.imageTotal₁_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.imageTotal₁_base

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.imageTotal₂_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.imageTotal₂_base

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.signedAction_distributes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.signedAction_distributes

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.honestAction₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.honestAction₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.honestAction₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.honestAction₂

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.carrierTotal₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.carrierTotal₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.carrierTotal₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.carrierTotal₂

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.honestContract₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.honestContract₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.honestContract₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Fold.honestContract₂

/-- info: 'Cryptix.CertiAkita.Direct.SignedMask.addr_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SignedMask.addr_unique

/-- info: 'Cryptix.CertiAkita.Direct.SignedMask.rest_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SignedMask.rest_mask

/-- info: 'Cryptix.CertiAkita.Direct.SignedMask.masked_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SignedMask.masked_bound

/-- info: 'Cryptix.CertiAkita.Direct.SignedMask.Problem.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SignedMask.Problem.unique

/-- info: 'Cryptix.CertiAkita.Direct.SignedMask.bad_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SignedMask.bad_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.draw

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.tape_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.tape_outside

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.tape_omit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.tape_omit

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.ran_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.ran_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.native

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.joint

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.seed_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.seed_stable

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.first_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.first_stable

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.seed_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.seed_parent

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.seed_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.seed_child

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.matrix₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.matrix₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.matrix₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.matrix₂

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.response₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.response₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.response₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.response₂

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.parent_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.parent_match

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.child_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.child_match

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.same₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.same₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.same₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.same₂

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.prior_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.prior_source

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.prior_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.prior_child

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.source_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.source_pair

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.child_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.child_pair

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.clash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.clash

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Selection.pair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.Selection.pair_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Selection.predicted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.Selection.predicted_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Selection.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.Selection.bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.child_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.child_branch

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.parent_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.parent_branch

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.prior

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.from_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.from_gap

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.classify

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.billed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.billed

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.lane_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.lane_bound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.signed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.signed_le

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.measured

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.byte_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.byte_event

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.pinned_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.pinned_reduction

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.pinned_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.pinned_curve

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.predicted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.predicted

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.transported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.transported

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.isolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.isolate

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.residual_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.residual_cost

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.costed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.costed

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.pinned_metered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.pinned_metered

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.addresses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.addresses

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.outside_other_draws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.outside_other_draws

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.counts' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.counts

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Refresh.complete_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.Refresh.complete_world

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Refresh.fresh_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.Refresh.fresh_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Refresh.cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.Refresh.cap

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Refresh.digit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.Refresh.digit_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Refresh.signed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.Refresh.signed_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.Refresh.paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.Refresh.paths

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.pinned_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.pinned_fresh

/-- info: 'Cryptix.CertiAkita.Direct.Product.Physical.pinned_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Product.Physical.pinned_charged
