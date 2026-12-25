import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfValuesPer

/-!
# The laid-out view reproduces the honest algebraic content, per-circuit widths

`HidingAlgOfReproduce.lean` for the model `HCircuitPer`: at the run challenges `c`, the view of
the honest prover at the record `toRec … cls c` and its decoding `decRec`, laid out as algebraic
content (`viewVals`), has the opened values (`opened_viewVals`, when the main columns of the
witness do not depend on `(β, γ)`) and the published sums (`accs_viewVals`) of the honest content.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeightsPer
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR q lg : ℕ} {β : Type}

/-- The main columns of the witness do not depend on `(β, γ)`. -/
def MainFixed (cl : (c : Fin n) → ColLayout (w c)) (wt : WitBG n w P) : Prop :=
  ∀ (b g : Fp3Model) (c : Fin n) (i : Fin (w c)), i ∈ (cl c).main →
    (wt b g).1 c i = (wt 0 0).1 c i

section Reproduce

variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (logMax : ℕ) (hgt : ℕ → ℕ → ℕ)
  (pre : StarkChal → Array (Array (Array Ext))) (cls : ByteZk.Claims)
  (L : DecodeZkPer.Layout n w S P R)

/-- The numerators of a record. -/
def numOfRec (x : Rec kOpen mw mo nR q lg) : NumFam n w P :=
  numAt x.beta x.gamma x.alpha x.acc0

/-- The decoding of a record for its own circuit. -/
noncomputable def decOf (x : Rec kOpen mw mo nR q lg) :
    HChal (circOf C₀ (numOfRec numAt) x) WR :=
  decRec WR L x

/-- **The opened values of the laid-out view are the honest ones.** -/
theorem opened_viewVals (V : (x : Rec kOpen mw mo nR q lg) → Fp3Model[X] →
      (Fin R → Fp3Model[X]) → β)
    (wt : WitBG n w P) (hmain : MainFixed cl wt) (c : RunChal) (r : Rand C₀ WR)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext)
    (fri' : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin' : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) :
    (honestVals C₀ numAt cl logMax hgt pre cls wt r fri fin).opened c.stark =
      (viewVals cl logMax hgt pre
        (viewAtP C₀ (numOfRec numAt) (toRec kOpen mw mo nR q lg)
          (decOf C₀ numAt L) V cls wt c r) fri' fin').opened c.stark := by
  have hm : ∀ (c' : Fin n) i, i ∈ (cl c').main →
      xCols C₀ (wt 0 0).1 r.1 c' i = xCols C₀ (witAt wt c).1 r.1 c' i := by
    intro c' i hi
    simp only [xCols, cols, witAt]
    rw [hmain (GoldilocksExt3.toModel c.stark.beta) (GoldilocksExt3.toModel c.stark.gamma) c' i hi]
  simp only [honestVals, honestOpened, viewVals, viewAtP, realView, realPre, colView,
    sliceView, maskView, ptView, evalsAt, mainPolys, lookPolys, maskPolys, slicePolys,
    randPolys, List.map_map, Function.comp_def, flat3, List.map_flatMap]
  congr 1
  · congr 1
    funext c'
    congr 2
    · refine congrArg List.toArray (List.map_congr_left fun i hi => ?_)
      rw [hm c' i hi]
      rfl
    · congr 1
      refine congrArg List.toArray (List.map_congr_left fun i hi => ?_)
      rw [hm c' i hi]
      rfl

/-- **The published sums of the laid-out view are the honest ones.** -/
theorem accs_viewVals (V : (x : Rec kOpen mw mo nR q lg) → Fp3Model[X] →
      (Fin R → Fp3Model[X]) → β)
    (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext)
    (fri' : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin' : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) :
    (honestVals C₀ numAt cl logMax hgt pre cls wt r fri fin).accs c.stark.beta c.stark.gamma =
      (viewVals cl logMax hgt pre
        (viewAtP C₀ (numOfRec numAt) (toRec kOpen mw mo nR q lg)
          (decOf C₀ numAt L) V cls wt c r) fri' fin').accs c.stark.beta c.stark.gamma :=
  rfl

end Reproduce

end Cryptix.CertiFRI.Zk.WholeProofPer
