import CryptixProofs.CertiAkita.DirectTailSignMachineCosts

/-!
# Oracle-dependent limits for signed comparison outputs

The game sees the optional result decoded from the CPU memory and
the same oracle that the CPU used. The two-table game uses the
actual reversible PLane03 router. Applying either guarantee needs
an implementation with the exact trace and result, the program's
query bound, and a supplied limit at its combined resource budget.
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

abbrev OneScore := Hash → Option Pair.Output → Prop
abbrev TwoScore := Pair.Joint → Option Pair.Output → Prop

variable {W : Type} [Fintype W]

def oneGame (C : Strategy W) (E : Pair.Solo W) (score : OneScore) :=
  probability C.prover xor C.calls (fun w H => E.cpu.success (score H) w H)

def twoGame (C : Strategy W) (E : Pair.Engine W) (score : TwoScore) :=
  Pair.pairRun router C (fun w t G => E.cpu.success (score G) (E.input w t) G)

def OneLimit (score : OneScore) (rate : Cost → ℝ) :=
  ∀ {V : Type} [Fintype V] (C : Strategy V) (E : Pair.Solo V) (m : ℕ) (cap : Cost),
    OneBounded C E m cap → oneGame C E score ≤ rate cap

def TwoLimit (score : TwoScore) (rate : Cost → ℝ) :=
  ∀ {V : Type} [Fintype V] (C : Strategy V) (E : Pair.Engine V) (n : ℕ) (cap : Cost),
    TwoBounded C E n cap → twoGame C E score ≤ rate cap

theorem OneComputed.exact {E : Pair.Solo W} {one : OneProgram W}
    (exec : OneComputed E one) (score : OneScore) (w : W) (H : Hash) :
    E.cpu.success (score H) w H ↔ score H ((one w).run H) :=
  (exec w H).exact (score H)

theorem TwoComputed.exact {E : Pair.Engine W} {two : TwoProgram W}
    (exec : TwoComputed E two) (score : TwoScore) (w t : W) (G : Pair.Joint) :
    E.cpu.success (score G) (E.input w t) G ↔ score G ((two w t).run G) :=
  (exec w t G).exact (score G)

theorem OneComputed.game {E : Pair.Solo W} {one : OneProgram W}
    (exec : OneComputed E one) (C : Strategy W) (score : OneScore) :
    oneGame C E score =
      probability C.prover xor C.calls (fun w H => score H ((one w).run H)) :=
  congrArg (probability C.prover xor C.calls)
    (funext fun w => funext fun H => propext (exec.exact score w H))

theorem TwoComputed.game {E : Pair.Engine W} {two : TwoProgram W}
    (exec : TwoComputed E two) (C : Strategy W) (score : TwoScore) :
    twoGame C E score =
      Pair.pairRun router C (fun w t G => score G ((two w t).run G)) :=
  congrArg (Pair.pairRun router C)
    (funext fun w => funext fun t => funext fun G => propext (exec.exact score w t G))

theorem one_bound (C : Strategy W) (E : Pair.Solo W) (one : OneProgram W) (m : ℕ)
    (bound : ∀ w, (one w).QueryBound m) (exec : OneComputed E one)
    (score : OneScore) (rate : Cost → ℝ) (limit : OneLimit score rate) :
    probability C.prover xor C.calls (fun w H => score H ((one w).run H)) ≤
      rate (oneCost C E m) := by
  rw [← exec.game C score]
  exact limit C E m _ (exec.bounded C bound)

theorem two_bound (C : Strategy W) (E : Pair.Engine W) (two : TwoProgram W) (n : ℕ)
    (bound : ∀ w t, (two w t).QueryBound n) (exec : TwoComputed E two)
    (score : TwoScore) (rate : Cost → ℝ) (limit : TwoLimit score rate) :
    Pair.pairRun router C (fun w t G => score G ((two w t).run G)) ≤
      rate (twoCost C E n) := by
  rw [← exec.game C score]
  exact limit C E n _ (exec.bounded C bound)

end Cryptix.CertiAkita.Direct.Tail.Sign
