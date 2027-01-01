import CryptixProofs.CertiAkita.DirectPairFind
import CryptixProofs.CertiAkita.DirectPairMachine

/-!
# Classical evidence processing after one measured preparation

Use the same result port as the pair experiment, retaining the
unmodified single address format. The program must emit the exact
normalized record and replay its log. Its costs include writing all
result bits and reserving the input, scratch and query log.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open ExtractRegistry.Observation (Plan forget)
open SignedMask (Problem rest)

open ExtractRegistry (Basis)
open Meter (Cost Circuit)

open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)

open ExtractMeter (Strategy keyWidth)
open Meter (Word bits Format)
open Refresh (Threshold)
open OracleReplay (trace trace_length_le)

open Meter.Matrix (answer_width answerBits answerBits_injective portCast)

variable {W : Type} [Fintype W]

def onePort (labels : W ↪ Word (bits W)) : Format Space Digest64 W (Option Output) where
  keyWidth := keyWidth
  key := ⟨ExtractMeter.encode,ExtractMeter.encode_injective⟩
  answer := (⟨answerBits,answerBits_injective⟩ : Digest64 ↪ Word 512).trans
    (portCast answer_width.symm).toEmbedding
  work := labels
  result := witnessFormat

structure Solo (W : Type) [Fintype W] where
  labels : W ↪ Word (bits W)
  cpu : Meter.Plan (onePort labels)

namespace Solo
variable (E : Solo W)

def Computed (front : Front) (s : Array F) (data : W → Observation) :=
  ∀ (w : W) (H : Hash), ∃ tr, E.cpu.run w H = some tr ∧
    tr.log = trace H (auditOne front s (data w)) ∧
    E.cpu.returns tr (normalize ((auditOne front s (data w)).run H))

def cost (C : Strategy W) := (C.portCost (onePort E.labels)).seq (E.cpu.reserve 1389)

def BoundedRun (C : Strategy W) (cap : Cost) :=
  ∀ (w : W) (H : Hash), ∃ tr, E.cpu.run w H = some tr ∧ tr.log.length ≤ 1389 ∧
    ((C.portCost (onePort E.labels)).seq (E.cpu.actual 1389 tr)).Fits cap

theorem reserve_calls (n : ℕ) : (E.cpu.reserve n).calls = n := Nat.zero_add n

theorem calls (C : Strategy W) : (E.cost C).calls = C.calls + 1389 :=
  congrArg (C.calls + ·) (E.reserve_calls 1389)

theorem time (C : Strategy W) :
    (E.cost C).time = keyWidth + 512 + bits W + C.tape.length + bits W +
      (E.cpu.reserve 1389).time := by
  simp only [cost,Cost.seq,Meter.Circuit.portCost,onePort,answer_width]

theorem width (C : Strategy W) :
    (E.cost C).width = max (keyWidth + 512 + bits W) (E.cpu.reserve 1389).width := by
  simp only [cost,Cost.seq,Meter.Circuit.portCost,onePort,answer_width]

variable {E} {front : Front} {s : Array F} {data : W → Observation}

theorem Computed.charged (exec : E.Computed front s data) (C : Strategy W) (w : W) (H : Hash) :
    ∃ tr, E.cpu.run w H = some tr ∧ tr.log = trace H (auditOne front s (data w)) ∧
      tr.log.length ≤ 1389 ∧
      ((C.portCost (onePort E.labels)).seq (E.cpu.actual 1389 tr)).calls = C.calls+tr.log.length ∧
      ((C.portCost (onePort E.labels)).seq (E.cpu.actual 1389 tr)).Fits (E.cost C) := by
  obtain ⟨tr,ok,log,_⟩ := exec w H
  have len : tr.log.length ≤ 1389 := by
    rw [log]
    exact trace_length_le H _ (auditOne_bound ..)
  refine ⟨tr,ok,log,len,?_,Cost.Fits.seq ⟨le_rfl,le_rfl,le_rfl⟩ (E.cpu.fits ok len)⟩
  change C.calls+(0+tr.log.length) = _
  rw [Nat.zero_add]

theorem Computed.bounded (exec : E.Computed front s data) (C : Strategy W) :
    E.BoundedRun C (E.cost C) := by
  intro w H
  obtain ⟨tr,ok,_,len,_,within⟩ := exec.charged C w H
  exact ⟨tr,ok,len,within⟩

theorem Computed.exact (exec : E.Computed front s data) (w : W) (H : Hash) :
    E.cpu.success (solved s) w H ↔ valid s ((auditOne front s (data w)).run H) := by
  obtain ⟨t,run,_,returns⟩ := exec w H
  unfold valid
  rw [← solved_iff]
  constructor
  · rintro ⟨r,y,run',out,yes⟩
    cases Option.some.inj (run'.symm.trans run)
    exact (onePort E.labels).result.unique out returns ▸ yes
  · intro yes
    exact ⟨t,_,run,returns,yes⟩

theorem Computed.probability (exec : E.Computed front s data) (C : Strategy W) :
    C.probability xor (E.cpu.success (solved s)) = single C s front data := by
  unfold single
  exact congrArg (C.probability xor) (funext fun w => funext fun H => propext (exec.exact w H))

end Solo

def SingleLimit (s : Array F) (rate : Cost → ℝ) :=
  ∀ (V : Type) [Fintype V] (C : Strategy V) (E : Solo V) (cap : Cost),
    E.BoundedRun C cap → C.probability xor (E.cpu.success (solved s)) ≤ rate cap

theorem single_bound {front : Front} {s : Array F} {data : W → Observation}
    (C : Strategy W) (E : Solo W) (exec : E.Computed front s data)
    (rate : Cost → ℝ) (bound : SingleLimit s rate) :
    single C s front data ≤ rate (E.cost C) := by
  rw [← exec.probability C]
  exact bound W C E _ (exec.bounded C)

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
