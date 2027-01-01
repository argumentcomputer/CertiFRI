import CryptixProofs.CertiAkita.BookLiftModel
import CryptixProofs.CertiAkita.BookPacking

/-!
# Exact non-setup terms of a lifted Stage 2 equation

Both functions are checked at the same public index, point and
challenge array. Their paired field model includes both packing
and the ordinary quotient tail. The setup contribution is separate.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookLift

open Fp128 (F)
open BookWire (Profile)
open BookSparse (Challenge)
open BookOracle (Plan plan? low high)


open Fp128.Ext (scalar)

variable {p : Profile} {e : Book.Equation} {cs : Array Challenge} {w v : F}

theorem weight_iff :
    weight? p e cs = some w ↔
      ∃ l, plan? p e.index = some l ∧ e.index < 2 ∧ Aligned l ∧
        BookPacking.Geometry l ∧
        BookPacking.Sized l e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
        scalar w = Model.total l e.body.challenges e.stage.prepared.tau1
          (scalar e.stage.prepared.alpha) cs := by
  rw [weight?,Option.map_eq_some_iff]
  constructor
  · rintro ⟨out,read,rfl⟩
    obtain ⟨l,h,i,aligned,g,size,rfl⟩ := components_iff.mp read
    exact ⟨l,h,i,aligned,g,size,Model.scalar_total ..⟩
  · rintro ⟨l,h,i,aligned,g,size,check⟩
    exact ⟨_,components_iff.mpr ⟨l,h,i,aligned,g,size,rfl⟩,
      BookSum.scalar_injective ((Model.scalar_total ..).trans check.symm)⟩

theorem paired_iff :
    weight? p e cs = some w ∧ BookPacking.weight? p e cs = some v ↔
      ∃ l, plan? p e.index = some l ∧ e.index < 2 ∧ Aligned l ∧
        BookPacking.Geometry l ∧
        BookPacking.Sized l e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
        scalar w = Model.total l e.body.challenges e.stage.prepared.tau1
          (scalar e.stage.prepared.alpha) cs ∧
        scalar v = BookPacking.Model.total l e.input.point e.body.challenges
          e.stage.prepared.tau1 (scalar e.stage.prepared.alpha) cs := by
  rw [weight_iff,BookPacking.weight_iff]
  constructor
  · rintro ⟨⟨l,h,i,a,g,size,hw⟩,⟨m,hm,_,_,_,hv⟩⟩
    obtain rfl := Option.some.inj (hm.symm.trans h)
    exact ⟨_,h,i,a,g,size,hw,hv⟩
  · rintro ⟨l,h,i,a,g,size,hw,hv⟩
    exact ⟨⟨l,h,i,a,g,size,hw⟩,⟨l,h,i,g,size,hv⟩⟩

end Cryptix.CertiAkita.BookLift
