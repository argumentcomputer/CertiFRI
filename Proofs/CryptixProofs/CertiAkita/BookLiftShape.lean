import Cryptix.CertiAkita.BookLift
import CryptixProofs.CertiAkita.BookPackingShape

/-!
# Volumes and indexing of the lifted relation

The physical lane chosen for the quotient tail follows the Z, E and
T witness segments and the packing quotient. The last D digit ends
at the start of the first compression map. The active plans have the
same gadget depth and radix for T and the ordinary quotient.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookLift

open Fp128 (F)
open BookWire (Profile)
open BookSparse (Challenge)
open BookOracle (Plan plan? low high)


def Aligned (l : Plan) : Prop :=
  let v := volumes l
  0 < v.ratio ∧ v.ratio * l.width = l.shape.dimension ∧
  v.ratio = 2^(BookPacking.packingBits l) ∧
  v.z * l.width = l.zLen ∧ v.e * l.width = l.eLen ∧ v.t * l.width = l.tLen ∧
  v.t = l.shape.blocks * l.innerRows * v.ratio * l.shape.openDigits ∧
  v.aStart * l.width = l.body + l.quotientDepth*l.width ∧
  v.bStart = v.aStart + l.innerRows * l.quotientDepth * v.ratio ∧
  v.dStart = v.bStart + l.slices * l.quotientDepth ∧
  (v.dStart + l.quotientDepth) * l.width = l.firstStart ∧
  v.dStart + l.quotientDepth ≤ 2^(l.level.rounds - l.level.lowBits) ∧
  1 + l.innerRows + l.slices + 1 + 2 = l.rhs.first ∧
  1 + l.innerRows + l.slices < 2^l.rhs.rowBits

instance alignedDecidable (l : Plan) : Decidable (Aligned l) := by
  unfold Aligned
  dsimp only
  infer_instance

theorem pinned (p : Profile) :
    (List.range (BookOracle.shapes p).size).all (fun i =>
      match plan? p i with
      | none => false
      | some l => decide (i < 2 → Aligned l)) = true := by
  cases p <;> decide +kernel

variable {p : Profile} {i : ℕ} {l : Plan}

theorem selected (h : plan? p i = some l) (early : i < 2) : Aligned l := by
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp h
  have size := (Array.getElem?_eq_some_iff.mp read).choose
  have ok := List.all_eq_true.mp (pinned p) i (List.mem_range.mpr size)
  rw [h] at ok
  exact of_decide_eq_true ok early

theorem components_iff {e : Book.Equation} {cs : Array Challenge} {out : Components} :
    components? p e cs = some out ↔
      ∃ l, plan? p e.index = some l ∧ e.index < 2 ∧ Aligned l ∧
        BookPacking.Geometry l ∧
        BookPacking.Sized l e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
        components l e.body.challenges e.stage.prepared.tau1 e.stage.prepared.alpha cs = out := by
  rw [components?,Option.bind_eq_bind,Option.bind_eq_some_iff]
  apply exists_congr
  intro v
  apply and_congr_right
  intro found
  have facts := BookPacking.selected found
  dsimp only
  split
  · rename_i valid
    obtain ⟨packing,size⟩ := BookPacking.fits_iff.mp valid
    have early := facts.1.mp packing
    rw [Option.some.injEq]
    exact ⟨fun eq => ⟨early,selected found early,facts.2 packing,size,eq⟩,
      fun h => h.2.2.2.2⟩
  · rename_i invalid
    refine iff_of_false (by simp) ?_
    rintro ⟨idx,_,_,size,_⟩
    exact invalid (BookPacking.fits_iff.mpr ⟨facts.1.mpr idx,size⟩)

end Cryptix.CertiAkita.BookLift
