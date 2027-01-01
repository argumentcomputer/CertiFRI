import CryptixProofs.CertiAkita.WideSlotsMleRuntime

/-!
# Recovery at a Boolean leaf and active XOR demands

At an arbitrary Boolean address the update vanishes outside positions
14 and 15. At these two positions, the wide row selectors determine
the exact correction. Adding the selected correction to a neutral
leaf yields the raw XOR fingerprint evaluated at the bus challenge.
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

open WideSupply (Selectors Exact Row Triple cpuOn enabled cell liftRow)
open WideLimb (upperByte32 addressHigh)
open Cryptix.CertiFRI.Stark.Model (fpPoly)

def bitPoint (b : Bits) (i : Fin 4) : E := if b i then 1 else 0

theorem point_bits (b : Bits) :
    point (bitPoint b) = (fun i => bitF (F := Fp5Model) (b i)) := by
  funext i
  cases eq : b i <;> simp [point,bitPoint,eq,GoldilocksExt5.toModel_zero,GoldilocksExt5.toModel_one]

def atBits (α β : E) (w : MacroRow E) (b : Bits) :=
  let r := bitPoint b
  WideAir.foldedCorrection α β (r 0) (r 1) (r 2) (r 3) w

attribute [local irreducible] WideAir.slot14 WideAir.slot15 WideAir.foldedCorrection

theorem boolean (α β : E) (w : MacroRow E) (b : Bits) :
    atBits α β w b =
      if natOfBits b = 14 then WideAir.slot14 α β w
      else if natOfBits b = 15 then WideAir.slot15 α β w else (0,0) := by
  apply model_injective
  have eq : model (atBits α β w b) = (num α β w b,den α β w b) := by
    have h := folded α β w (bitPoint b)
    rw [point_bits,mleEval_bool,mleEval_bool] at h
    exact h
  rw [eq]
  by_cases a : natOfBits b = 14
  · simp [num,den,patch,model,a]
  by_cases c : natOfBits b = 15
  · simp [num,den,patch,model,c]
  simp [num,den,patch,model,a,c,GoldilocksExt5.toModel_zero]

theorem at14 (α β : E) (w : MacroRow E) :
    atBits α β w (address false) = WideAir.slot14 α β w := by
  rw [boolean,ite_eq_left index14]

theorem at15 (α β : E) (w : MacroRow E) :
    atBits α β w (address true) = WideAir.slot15 α β w := by
  rw [boolean,index15,ite_eq_right (by decide : (15:ℕ) ≠ 14),ite_eq_left rfl]

theorem on_cube {α β : E} {x : Array E} {w : MacroRow E} {prev : ShiftIn E}
    {old : E × E} (b : Bits)
    (valid : evalCore16LogupLeaves α β x (Array.ofFn (bitPoint b)) w prev = some old) :
    WideAir.evalLeaves α β x (Array.ofFn (bitPoint b)) w prev =
      some (WideAir.addPair old (atBits α β w b)) := by
  have size : (Array.ofFn (bitPoint b)).size = 4 := Array.size_ofFn
  have eq : asPoint (Array.ofFn (bitPoint b)) size = bitPoint b := by
    funext i
    rw [asPoint,Array.getElem_ofFn]
  have h := eval_of_old size valid
  dsimp only at h
  rw [eq] at h
  exact h

def Delivered (α β : E) (correction : E × E) (x : Goldilocks) :=
  WideLimb.supplied x ∧ correction = WideSupply.demand α β x ∧
    model (WideAir.addPair (0,1) correction) =
      (1,α.toModel - (fpPoly (WideSupply.encode (WideSupply.byte x))).eval β.toModel)

private theorem delivered {α β : E} {correction : E × E} {x : Goldilocks}
    (byte : WideLimb.supplied x) (eq : correction = WideSupply.demand α β x) :
    Delivered α β correction x := by
  subst correction
  have both := WideSupply.inserted α β x
  exact ⟨byte,rfl,Prod.ext both.1 both.2⟩

variable (α β : E) {trace : List Row} {other : List Triple} {w : Row}
    (h : Exact trace other) (mem : w ∈ trace) (select : Selectors w)
include h mem select

theorem cpu (on : cpuOn w) :
    Delivered α β (atBits α β (liftRow w) (address true))
      (upperByte32 (w 1 0) (w 1 12) (w 1 13) (w 1 14)) := by
  refine delivered (h.cpu mem on).2.2.2 ?_
  rw [at15,select.slot15,ite_eq_left on]

theorem delta (on : enabled w) :
    Delivered α β (atBits α β (liftRow w) (address false))
      (upperByte32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8)) := by
  refine delivered (h.delta mem on).2.2.2 ?_
  rw [at14,select.slot14,ite_eq_left on]

theorem memory (on : cell w) :
    Delivered α β (atBits α β (liftRow w) (address false))
      (addressHigh (w 0 0) (w 0 1) (w 0 2)) ∧
    Delivered α β (atBits α β (liftRow w) (address true))
      (upperByte32 (w 0 3) (w 0 4) (w 0 5) (w 0 6)) := by
  have noCpu : ¬ cpuOn w := fun yes => select.exclusive yes on
  have noAccess : ¬ enabled w := fun yes => noCpu (WideSupply.enabled_cpu yes)
  obtain ⟨addr,time⟩ := h.memory mem on
  refine ⟨delivered addr.2.2 ?_,delivered time.2.2.2 ?_⟩
  · rw [at14,select.slot14,ite_eq_right noAccess,ite_eq_left on]
  · rw [at15,select.slot15,ite_eq_right noCpu,ite_eq_left on]

end Cryptix.CertiAkita.WideSlotsMle
