import Cryptix.CertiAkita.BookPacking
import CryptixProofs.CertiAkita.BookSumStage1

/-!
# Public coefficient-packing geometry and input checks

The four active layouts are selected by the profile and fold number.
The Z, E and quotient ranges are aligned on the coefficient axes used
by the contractions. The public point has the exact number of packing,
tail, position and block coordinates.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookPacking

open Fp128 (F)
open BookWire (Profile)
open BookSparse (Challenge)
open BookOracle (Plan plan? low high)


def Geometry (l : Plan) : Prop :=
  l.shape.dimension = 2^(ringBits l) ∧
  packingBits l + l.level.lowBits = ringBits l ∧
  l.shape.dimension = 2^(packingBits l) * l.width ∧
  ringBits l + l.shape.positionBits ≤ l.shape.inputBits ∧
  ringBits l ≤ l.level.rounds ∧
  l.shape.blocks ≤ 2^(l.shape.inputBits - (ringBits l + l.shape.positionBits)) ∧
  l.zLen % l.width = 0 ∧ l.body % l.width = 0 ∧
  l.zLen + l.eLen ≤ l.body ∧ l.body + l.quotientDepth*l.width ≤ l.shape.fields ∧
  l.shape.fields ≤ 2^l.level.rounds ∧
  l.shape.openDigits = 43 ∧ l.quotientDepth = 43 ∧ l.level.basis = 8 ∧
  ((l.shape.innerDigits = 8 ∧ innerBase l = 65536) ∨
   (l.shape.innerDigits = 1 ∧ innerBase l = 8))

instance geometryDecidable (l : Plan) : Decidable (Geometry l) := by unfold Geometry; infer_instance

theorem pinned (p : Profile) :
    (List.range (BookOracle.shapes p).size).all (fun i =>
      match plan? p i with
      | none => false
      | some l => decide ((l.level.packing = true ↔ i < 2) ∧
          (l.level.packing = true → Geometry l))) = true := by
  cases p <;> decide +kernel

variable {p : Profile} {i : ℕ} {l : Plan} {input r tau : Array F} {cs : Array Challenge}

theorem selected (h : plan? p i = some l) :
    (l.level.packing = true ↔ i < 2) ∧ (l.level.packing = true → Geometry l) := by
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp h
  have size := (Array.getElem?_eq_some_iff.mp read).choose
  have ok := List.all_eq_true.mp (pinned p) i (List.mem_range.mpr size)
  rw [h] at ok
  exact of_decide_eq_true ok

def Sized (l : Plan) (input r tau : Array F) (cs : Array Challenge) : Prop :=
  input.size = l.shape.inputBits ∧ r.size = l.level.rounds ∧
  tau.size = l.rhs.rowBits ∧ cs.size = l.shape.blocks ∧
  ∀ c ∈ cs, c.row.size = l.width

theorem fits_iff :
    fits l input r tau cs = true ↔ l.level.packing = true ∧ Sized l input r tau cs := by
  simp only [fits,Sized,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true_iff_forall_mem,and_assoc]

theorem Sized.axes (g : Geometry l) (h : Sized l input r tau cs) :
    (low input (packingBits l)).size = packingBits l ∧
    (input.extract (packingBits l) (ringBits l)).size = l.level.lowBits ∧
    (input.extract (ringBits l) (ringBits l + l.shape.positionBits)).size = l.shape.positionBits ∧
    l.shape.blocks ≤ 2^(high input (ringBits l + l.shape.positionBits)).size ∧
    (low r l.level.lowBits).size = l.level.lowBits ∧
    (low (high r (packingBits l)) l.level.lowBits).size = l.level.lowBits := by
  obtain ⟨_,axis,_,width,rounds,blocks,_⟩ := g
  simp only [low,high,Array.size_extract,h.1,h.2.1]
  refine ⟨by omega,by omega,by omega,?_,by omega,by omega⟩
  simpa only [min_self] using blocks

theorem components_iff {e : Book.Equation} {out : Components} :
    components? p e cs = some out ↔
      ∃ l, plan? p e.index = some l ∧ e.index < 2 ∧ Geometry l ∧
        Sized l e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
        components l e.input.point e.body.challenges e.stage.prepared.tau1
          e.stage.prepared.alpha cs = out := by
  rw [components?,Option.bind_eq_bind,Option.bind_eq_some_iff]
  apply exists_congr
  intro v
  apply and_congr_right
  intro found
  have facts := selected found
  dsimp only
  split
  · rename_i valid
    obtain ⟨packing,size⟩ := fits_iff.mp valid
    rw [Option.some.injEq]
    exact ⟨fun eq => ⟨facts.1.mp packing,facts.2 packing,size,eq⟩,fun h => h.2.2.2⟩
  · rename_i invalid
    refine iff_of_false (by simp) ?_
    rintro ⟨idx,_,size,_⟩
    exact invalid (fits_iff.mpr ⟨facts.1.mpr idx,size⟩)

end Cryptix.CertiAkita.BookPacking
