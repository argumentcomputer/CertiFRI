import CryptixProofs.CertiAkita.DirectTailSignMachineCPU

/-!
# Combined preparation and CPU budgets

The single preparation retains its measured label at the one-table
port. The paired preparation pays for both runs, routing and scratch
initialization at the PLane03 selector. Sequential composition reuses
space only after the port costs have been included.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open Product.Physical
open ExtractMeter (Strategy keyWidth)
open Meter (Cost Format Plan bits ioTicks)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (probability xor)
open OracleReplay (trace trace_length_le)

variable {W : Type} [Fintype W]

def OneComputed (E : Pair.Solo W) (one : OneProgram W) :=
  ∀ w H, CPU.Executes E.cpu w H (one w)

def TwoComputed (E : Pair.Engine W) (two : TwoProgram W) :=
  ∀ w t G, CPU.Executes E.cpu (E.input w t) G (two w t)

def oneCost (C : Strategy W) (E : Pair.Solo W) (m : ℕ) :=
  (C.portCost (Pair.onePort E.labels)).seq (E.cpu.reserve m)

def twoCost (C : Strategy W) (E : Pair.Engine W) (n : ℕ) :=
  (Pair.pairCost router C).seq (E.cpu.reserve n)

def OneBounded (C : Strategy W) (E : Pair.Solo W) (m : ℕ) (cap : Cost) :=
  ∀ w H, CPU.Within E.cpu w H (C.portCost (Pair.onePort E.labels)) m cap

def TwoBounded (C : Strategy W) (E : Pair.Engine W) (n : ℕ) (cap : Cost) :=
  ∀ w t G, CPU.Within E.cpu (E.input w t) G (Pair.pairCost router C) n cap

theorem one_resources (C : Strategy W) (E : Pair.Solo W) (m : ℕ) :
    (oneCost C E m).calls = C.calls + m ∧
    (oneCost C E m).time = keyWidth + 512 + bits W + C.tape.length + bits W +
      (E.cpu.reserve m).time ∧
    (oneCost C E m).width = max (keyWidth + 512 + bits W) (E.cpu.reserve m).width := by
  refine ⟨congrArg (C.calls + ·) (E.reserve_calls m),?_⟩
  simp only [oneCost,Cost.seq,Meter.Circuit.portCost,Pair.onePort,Meter.Matrix.answer_width,and_self]

theorem two_resources (C : Strategy W) (E : Pair.Engine W) (n : ℕ) :
    (twoCost C E n).calls = 2*C.calls + n ∧
    (twoCost C E n).time = 2*(Pair.portWidth W + C.tape.length + bits W) +
      145 + C.calls*582 + (E.cpu.reserve n).time ∧
    (twoCost C E n).width = max (Pair.portWidth W + 145 + bits W)
      (E.cpu.reserve n).width := by
  obtain ⟨calls,time,width⟩ := router_cost C
  have reserve : (E.cpu.reserve n).calls = n := Nat.zero_add n
  simp only [twoCost,Cost.seq,calls,time,width,reserve,and_self]

namespace OneComputed

variable {E : Pair.Solo W} {one : OneProgram W} {m : ℕ}

theorem representable (exec : OneComputed E one) (w : W) (H : Hash) :
    Pair.Wire.Fits ((one w).run H) := by
  obtain ⟨t,_,_,out⟩ := exec w H
  exact (Pair.witness_representable _).mp ⟨t.memory ∘ E.cpu.output,out⟩

theorem charged (exec : OneComputed E one) (C : Strategy W)
    (bound : ∀ w, (one w).QueryBound m) (w : W) (H : Hash) :
    ∃ tr, E.cpu.run w H = some tr ∧ tr.log = trace H (one w) ∧
      E.cpu.returns tr ((one w).run H) ∧ tr.log.length ≤ m ∧
      tr.ticks = E.cpu.code.length + tr.log.length * ioTicks keyWidth Digest64 ∧
      ((C.portCost (Pair.onePort E.labels)).seq (E.cpu.actual m tr)).calls =
        C.calls + tr.log.length ∧
      ((C.portCost (Pair.onePort E.labels)).seq (E.cpu.actual m tr)).Fits (oneCost C E m) :=
  (exec w H).charged (C.portCost (Pair.onePort E.labels)) (bound w)

theorem bounded (exec : OneComputed E one) (C : Strategy W)
    (bound : ∀ w, (one w).QueryBound m) : OneBounded C E m (oneCost C E m) :=
  fun w H => (exec w H).within _ (bound w)

end OneComputed

namespace TwoComputed

variable {E : Pair.Engine W} {two : TwoProgram W} {n : ℕ}

theorem representable (exec : TwoComputed E two) (w t : W) (G : Pair.Joint) :
    Pair.Wire.Fits ((two w t).run G) := by
  obtain ⟨tr,_,_,out⟩ := exec w t G
  exact (Pair.witness_representable _).mp ⟨tr.memory ∘ E.cpu.output,out⟩

theorem charged (exec : TwoComputed E two) (C : Strategy W)
    (bound : ∀ w t, (two w t).QueryBound n) (w t : W) (G : Pair.Joint) :
    ∃ tr, E.cpu.run (E.input w t) G = some tr ∧ tr.log = trace G (two w t) ∧
      E.cpu.returns tr ((two w t).run G) ∧ tr.log.length ≤ n ∧
      tr.ticks = E.cpu.code.length + tr.log.length * ioTicks (keyWidth+1) Digest64 ∧
      ((Pair.pairCost router C).seq (E.cpu.actual n tr)).calls = 2*C.calls + tr.log.length ∧
      ((Pair.pairCost router C).seq (E.cpu.actual n tr)).Fits (twoCost C E n) := by
  have paid := (exec w t G).charged (Pair.pairCost router C) (bound w t)
  rw [(router_cost C).1] at paid
  exact paid

theorem bounded (exec : TwoComputed E two) (C : Strategy W)
    (bound : ∀ w t, (two w t).QueryBound n) : TwoBounded C E n (twoCost C E n) :=
  fun w t G => (exec w t G).within _ (bound w t)

end TwoComputed

end Cryptix.CertiAkita.Direct.Tail.Sign
