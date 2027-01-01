import CryptixProofs.CertiAkita.BookPackingModel

/-!
# Exact coefficient-packing weight at the replayed opening

Both directions preserve the independently supplied sparse rows,
the pinned live shape and the exact input and replayed points.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookPacking

open Fp128 (F)
open BookWire (Profile)
open BookSparse (Challenge)
open BookOracle (Plan plan? low high)


open Fp128.Ext (scalar)

theorem weight_iff {p : Profile} {e : Book.Equation} {cs : Array Challenge} {w : F} :
    weight? p e cs = some w ↔
      ∃ l, plan? p e.index = some l ∧ e.index < 2 ∧ Geometry l ∧
        Sized l e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
        scalar w = Model.total l e.input.point e.body.challenges e.stage.prepared.tau1
          (scalar e.stage.prepared.alpha) cs := by
  rw [weight?,Option.map_eq_some_iff]
  constructor
  · rintro ⟨out,read,rfl⟩
    obtain ⟨l,h,i,g,size,rfl⟩ := components_iff.mp read
    exact ⟨l,h,i,g,size,Model.scalar_total ..⟩
  · rintro ⟨l,h,i,g,size,check⟩
    exact ⟨_,components_iff.mpr ⟨l,h,i,g,size,rfl⟩,
      BookSum.scalar_injective ((Model.scalar_total ..).trans check.symm)⟩

end Cryptix.CertiAkita.BookPacking
