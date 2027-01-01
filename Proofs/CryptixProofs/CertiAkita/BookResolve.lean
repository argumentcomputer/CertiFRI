import Cryptix.CertiAkita.BookVerify
import CryptixProofs.CertiAkita.BookSetup
import CryptixProofs.CertiAkita.BookScan
import CryptixProofs.CertiAkita.BookLift
import CryptixProofs.CertiAkita.BookOracle

/-!
# Evaluate the exact Stage 2 equation at the recorded point

A direct evaluation covers the active prefix of the seed-derived
setup matrix. In the packing case the consistency, quotient and
physical terms share the same ring-switch point and challenges.
Later levels use the reduced relation with no packing term.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookScan
open Fp128 (F)
open Fp128.Ext (scalar)
open BookWire (Profile)
open BookSparse (Challenge)
open BookOracle (Plan Weights Inputs)
open BookSum (scalar_add)

def Account (p : Plan) (e : Book.Equation) (setup : Array F)
    (cs : Array Challenge) (w : Weights) : Prop :=
  Model.Covered p e setup ∧
  if e.index < 2 then
    BookLift.Aligned p ∧ BookPacking.Geometry p ∧
    BookPacking.Sized p e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
    scalar w.relation = Model.matrix p e setup + BookLift.Model.total p e.body.challenges
      e.stage.prepared.tau1 (scalar e.stage.prepared.alpha) cs ∧
    ∃ v, w.packing = some v ∧
      scalar v = BookPacking.Model.total p e.input.point e.body.challenges
        e.stage.prepared.tau1 (scalar e.stage.prepared.alpha) cs
  else
    p.level.packing = false ∧ w.packing = none ∧
    scalar w.relation = Model.matrix p e setup + BookReduced.Model.structured p e cs

variable {profile : Profile} {setup : Array F} {p : Plan} {e : Book.Equation}
  {cs : Array Challenge} {w : Weights}

theorem account (selected : BookOracle.plan? profile e.index = some p)
    (ok : weights? profile setup e cs = some w) : Account p e setup cs w := by
  unfold weights? at ok
  rw [selected] at ok
  obtain ⟨_,pick,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases pick
  obtain ⟨fixed,measured,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨structured,computed,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨cover,eq⟩ := Model.scan_correct selected measured
  refine ⟨cover,?_⟩
  unfold structured? at computed
  dsimp only at ok
  split
  · rename_i early
    rw [ite_eq_left early] at computed ok
    obtain ⟨packing,term,done⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp term
    obtain rfl := Option.some.inj done
    obtain ⟨l,plan,_,geometry,packing,size,total,value⟩ := BookLift.paired_iff.mp ⟨computed,hv⟩
    obtain rfl := Option.some.inj (plan.symm.trans selected)
    refine ⟨geometry,packing,size,?_,v,rfl,value⟩
    exact (scalar_add ..).trans (congrArg₂ (· + ·) eq total)
  · rename_i late
    rw [ite_eq_right late] at computed ok
    obtain rfl := Option.some.inj ok
    obtain ⟨l,inputs,plain,total⟩ := (BookReduced.weight_iff ..).mp computed
    obtain rfl := Option.some.inj (inputs.plan.symm.trans selected)
    exact ⟨plain,rfl,(scalar_add ..).trans (congrArg₂ (· + ·) eq total.symm)⟩

structure Evaluated (profile : Profile) (setup : Array F) (s : BookOracle.Setup)
    (e : Book.Equation) (p : Plan) (cs : Array Challenge) (w : Weights) : Prop where
  inputs : Inputs profile e p cs
  history : BookSum.Accepted p.level.rounds 3 (Book.linear e.claims e.stage) none
    e.body.bodies e.body.challenges e.target
  weights : Account p e setup cs w
  mode : w.packing.isSome = p.level.packing
  terminal : BookOracle.Model.expected p e s w = scalar e.target

theorem evaluated {s : BookOracle.Setup}
    (h : BookOracle.Resolved profile s (weights? profile setup) e) :
    ∃ p cs w, Evaluated profile setup s e p cs w := by
  obtain ⟨p,rows,v,inputs,eval,mode,term⟩ := h
  exact ⟨p,rows,v,inputs,inputs.history,account inputs.plan eval,mode,term⟩

end Cryptix.CertiAkita.BookScan
