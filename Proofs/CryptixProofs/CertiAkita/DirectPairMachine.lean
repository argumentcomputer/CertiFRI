import CryptixProofs.CertiAkita.DirectPairKernel
import CryptixProofs.CertiAkita.DirectPairChoose

/-!
# Metering the pair comparator on the two measured words

The classical component gets the two work words in order. It must
produce the normalized output and the precise log of the bounded
comparison program. Its key and answer ports and the entire witness
encoding are fixed. The deployment proof still needs an actual
command list realizing each of these specifications.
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

abbrev Machine (W : Type) [Fintype W] := Meter.Plan (ports W witnessFormat)

variable {W : Type} [Fintype W]

structure Engine (W : Type) [Fintype W] where
  labels : W ↪ Word (bits W)
  cpu : Machine W

namespace Engine
variable (E : Engine W)

def input (w t : W) := wire E.labels w t

def Computed (front : Front) (x : Input) (s : Array F) (data : W → Observation) (j : Job) :=
  ∀ (a b : W) (G : Joint), ∃ tr,
    E.cpu.run (E.input a b) G = some tr ∧
    tr.log = trace G (submit front x s j (data a) (data b)) ∧
    E.cpu.returns tr (normalize ((submit front x s j (data a) (data b)).run G))

def cost (j : Job) (C : Strategy W) :=
  (preparation C j).seq (E.cpu.reserve j.calls)

def BoundedRun (j : Job) (C : Strategy W) (cap : Cost) :=
  ∀ (a b : W) (G : Joint), ∃ tr, E.cpu.run (E.input a b) G = some tr ∧
    tr.log.length ≤ j.calls ∧
    ((preparation C j).seq (E.cpu.actual j.calls tr)).Fits cap

theorem calls (j : Job) (C : Strategy W) :
    (E.cost j C).calls = 2*C.calls + j.calls := by
  rw [cost,Cost.seq,preparation_queries]
  change 2*C.calls+(0+j.calls) = _
  rw [Nat.zero_add]

theorem time (j : Job) (C : Strategy W) :
    (E.cost j C).time = (preparation C j).time + (E.cpu.reserve j.calls).time := rfl

theorem width (j : Job) (C : Strategy W) :
    (E.cost j C).width = max (preparation C j).width (E.cpu.reserve j.calls).width := rfl

theorem output_width : (ports W witnessFormat).result.width = 2147483747 := rfl

variable {E} {front : Front} {x : Input} {s : Array F} {data : W → Observation} {j : Job}

theorem Computed.charged (exec : E.Computed front x s data j) (C : Strategy W)
    (a b : W) (G : Joint) :
    ∃ tr, E.cpu.run (E.input a b) G = some tr ∧
      tr.log = trace G (submit front x s j (data a) (data b)) ∧
      tr.log.length ≤ j.calls ∧
      ((preparation C j).seq (E.cpu.actual j.calls tr)).calls = 2*C.calls+tr.log.length ∧
      ((preparation C j).seq (E.cpu.actual j.calls tr)).Fits (E.cost j C) := by
  obtain ⟨tr,run,log,_⟩ := exec a b G
  have bound : tr.log.length ≤ j.calls := by
    rw [log]
    exact trace_length_le G _ (submit_bound ..)
  refine ⟨tr,run,log,bound,?_,Cost.Fits.seq ⟨le_rfl,le_rfl,le_rfl⟩ (E.cpu.fits run bound)⟩
  rw [Cost.seq,preparation_queries]
  change 2*C.calls+(0+tr.log.length) = _
  rw [Nat.zero_add]

theorem Computed.bounded (exec : E.Computed front x s data j) (C : Strategy W) :
    E.BoundedRun j C (E.cost j C) := by
  intro a b G
  obtain ⟨tr,run,_,len,_,within⟩ := exec.charged C a b G
  exact ⟨tr,run,len,within⟩

def scored (E : Engine W) (s : Array F) (a b : W) (G : Joint) :=
  E.cpu.success (solved s) (E.input a b) G

theorem Computed.exact (exec : E.Computed front x s data j) (a b : W) (G : Joint) :
    E.scored s a b G ↔ success front x s data j a b G := by
  obtain ⟨t,run,_,returns⟩ := exec a b G
  unfold success valid
  rw [← solved_iff]
  constructor
  · rintro ⟨r,y,run',out,yes⟩
    cases Option.some.inj (run'.symm.trans run)
    exact (ports W witnessFormat).result.unique out returns ▸ yes
  · intro yes
    exact ⟨t,_,run,returns,yes⟩

theorem Computed.probability (exec : E.Computed front x s data j) (C : Strategy W) :
    pairRun j.router C (E.scored s) = award C front x s data j := by
  have eq : E.scored s = success front x s data j :=
    funext fun a => funext fun b => funext fun G => propext (exec.exact a b G)
  rw [eq,award]
end Engine

/-- A limit on the fixed success predicate under a joint two-table
oracle. The arguments include all output acquisition and port costs. -/
def PairLimit (s : Array F) (rate : Cost → ℝ) :=
  ∀ (V : Type) [Fintype V] (C : Strategy V) (j : Job) (E : Engine V) (cap : Cost),
    E.BoundedRun j C cap → pairRun j.router C (E.scored s) ≤ rate cap

theorem comparison_bound {front : Front} {x : Input} {s : Array F}
    {data : W → Observation} {j : Job} (C : Strategy W)
    (pin : QuadSetup.derive? x.profile.capacity = some s)
    (E : Engine W) (exec : E.Computed front x s data j)
    (rate : Cost → ℝ) (bound : PairLimit s rate) :
    experiment C front x s data j ≤ rate (E.cost j C) := by
  refine (experiment_le C front x s data j pin).trans ?_
  rw [← exec.probability C]
  exact bound W C j E _ (exec.bounded C)

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
