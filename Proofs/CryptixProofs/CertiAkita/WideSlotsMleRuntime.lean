import CryptixProofs.CertiAkita.WideSlotsMle

/-!
# The executable wide LogUp evaluator returns the adjusted MLE

A successful result identifies the original evaluator result on the
same point. Conversely the projected correction determines the result
uniquely. The update theorem is independent of how the old arrays are
represented.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideSlotsMle

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Multilinear
open Cryptix.CertiWHIR.Ext5Air (MacroRow)
open Cryptix.CertiWHIR.Blake2b512Air (ShiftIn)
open Cryptix.CertiWHIR.Hop4Air (evalCore16LogupLeaves)
open WideAir (E)
open scoped Classical

open Cryptix.CertiWHIR.Exec.Ext5AirSound (toModel_injective)

def asPoint (r : Array E) (size : r.size = 4) : Fin 4 → E :=
  fun i => r[i.val]'(by rw [size];exact i.isLt)

theorem model_injective : Function.Injective model := by
  intro p q h
  exact Prod.ext (toModel_injective (congrArg Prod.fst h))
    (toModel_injective (congrArg Prod.snd h))

variable {α β : E} {x r : Array E} {w : MacroRow E} {prev : ShiftIn E} {result : E × E}

attribute [local irreducible] evalCore16LogupLeaves WideAir.foldedCorrection

theorem eval_of_old (size : r.size = 4) {old : E × E}
    (valid : evalCore16LogupLeaves α β x r w prev = some old) :
    let z := asPoint r size
    WideAir.evalLeaves α β x r w prev =
      some (WideAir.addPair old (WideAir.foldedCorrection α β (z 0) (z 1) (z 2) (z 3) w)) := by
  rw [WideAir.evalLeaves,dite_eq_left size,valid]
  rfl

theorem eval (ok : WideAir.evalLeaves α β x r w prev = some result) :
    ∃ (size : r.size = 4) (old : E × E), evalCore16LogupLeaves α β x r w prev = some old ∧
      let z := point (asPoint r size)
      model result =
        (old.1.toModel + mleEval (num α β w) z,old.2.toModel + mleEval (den α β w) z) := by
  by_cases size : r.size = 4
  · have found := ok
    rw [WideAir.evalLeaves,dite_eq_left size] at found
    obtain ⟨old,valid,_⟩ := Option.bind_eq_some_iff.mp found
    rw [eval_of_old size valid,Option.some.injEq] at ok
    subst result
    exact ⟨size,old,valid,corrected α β w (asPoint r size) old⟩
  · rw [WideAir.evalLeaves,dite_eq_right size] at ok
    contradiction

theorem eval_iff :
    WideAir.evalLeaves α β x r w prev = some result ↔
    ∃ (size : r.size = 4) (old : E × E), evalCore16LogupLeaves α β x r w prev = some old ∧
      let z := point (asPoint r size)
      model result =
        (old.1.toModel + mleEval (num α β w) z,old.2.toModel + mleEval (den α β w) z) := by
  refine ⟨eval,?_⟩
  rintro ⟨size,old,valid,eq⟩
  rw [eval_of_old size valid,Option.some.injEq]
  exact model_injective ((corrected α β w (asPoint r size) old).trans eq.symm)

theorem eval_updated (ok : WideAir.evalLeaves α β x r w prev = some result) :
    ∃ (size : r.size = 4) (old : E × E), evalCore16LogupLeaves α β x r w prev = some old ∧
      let z := point (asPoint r size)
      ∀ n d : Bits → Fp5Model, model old = (mleEval n z,mleEval d z) →
      model result = (mleEval (fun i => n i + num α β w i) z,
        mleEval (fun i => d i + den α β w i) z) := by
  obtain ⟨size,old,valid,eq⟩ := eval ok
  refine ⟨size,old,valid,fun n d values => ?_⟩
  obtain ⟨hn,hd⟩ := Prod.mk.inj values
  rw [eq,hn,hd,mleEval_add,mleEval_add]

end Cryptix.CertiAkita.WideSlotsMle
