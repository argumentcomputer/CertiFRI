import CryptixProofs.CertiAkita.DirectFoldPinned

/-! Kernel dependency checks for the physical rows and conditional native PCS reduction. -/

open Cryptix.CertiAkita.Direct.Product

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.available

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.equations_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.equations_iff

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.order_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.order_agrees

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.binaryPath_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.binaryPath_cells

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.binaryCells_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.binaryCells_iff

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.binary_ranges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.binary_ranges

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.pathAction_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.pathAction_grid

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.signed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.signed_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.compact_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.compact_at

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.decoded₁_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.decoded₁_exact

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.decoded₂_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.decoded₂_exact

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.source_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.source_paths

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.child_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.child_paths

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.response_equations₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.response_equations₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.response_equations₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.response_equations₂

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.previous_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.previous_eq

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.original₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.original₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.original₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.original₂

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.child_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.child_report

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.parent_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.parent_report

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.frame

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.Frame.application' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.Frame.application

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.parent

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.child

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.recovered

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.source_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.source_checked

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.child_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.child_checked

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.Checked.narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.Checked.narrow

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.explains₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.explains₁

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.explains₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.explains₂

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.child_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.child_comparison

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.source_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.source_comparison

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.gap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.gap_iff

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.prior_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.prior_measured

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.physical_miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.physical_miss

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.native_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.native_event

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.native_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.native_reduction

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.native_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.native_sound

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.native_predicted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.native_predicted

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.native_transported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.native_transported

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.byte_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.byte_failure

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.byte_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.byte_count

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.pinned_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.pinned_reduction

/-- info: 'Cryptix.CertiAkita.Direct.Product.Fold.pinned_metered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fold.pinned_metered
