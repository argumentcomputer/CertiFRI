import CryptixProofs.CertiAkita.DirectTailReadout
import CryptixProofs.CertiAkita.DirectTailRouter

/-!
# A metered two-output game for the third commitment

A fresh copy of the oracle is used only at the tail product tag.
The classical decoder must write both full arrays to a bit-addressed
output. Its width, execution time and output size count separately
from the proof transmitted to the verifier. This defines a game and
a concrete billing rule, without asserting any bound on success.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F L model)
open QuadCube (cube)
open QuadRound (Wrong beginAt Hit)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash Register)
open Product (Query cursor cursor_advance)
open DigitCheck (Program andThen? run_next)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open OracleReplay (trace)
open scoped Classical

open Cryptix.CertiAkita.Direct.Sequential (Packet Public)
open Product.Physical (reader)
open Product.Physical (failed failure)
open ExtractRegistry (Basis World Samples mass marginal born born_nonneg disturbance)
open Product.Physical
open ExtractMeter (Strategy)
open Meter (Cost Word bits)

namespace Comparison

open QuadSuccessor (Columns)
open Product.Physical.Pair (ports wire pairRun pairCost Joint)

abbrev Output (a : Profile) := Columns 1 (active a) × Columns 1 (active a)

def format (a : Profile) : Meter.Output (Output a) where
  width := (active a*1*128)+(active a*1*128)
  code v := some (Pair.Wire.cat (Pair.Wire.payload v.1) (Pair.Wire.payload v.2))
  unique := by
    intro x y v left right
    obtain ⟨e,f⟩ := Pair.Wire.halves (Option.some.inj (left.trans right.symm))
    exact Prod.ext (Pair.Wire.payload_inj e) (Pair.Wire.payload_inj f)

theorem bits_of_output (a : Profile) : (format a).width = 256 * active a := by
  cases a <;> decide +kernel

def cells (a : Profile) (u : Array F) : Columns 1 (active a) :=
  fun i _ => u.getD i.val 0

theorem unique {a : Profile} {u v : Array F} (l : u.size = active a)
    (r : v.size = active a) (eq : cells a u = cells a v) : u = v := by
  apply Array.ext (l.trans r.symm)
  intro i hi hj
  have same := congrFun (congrFun eq ⟨i,hi.trans_eq l⟩) 0
  simpa only [cells,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,
    Array.getElem?_eq_getElem hj,Option.getD_some] using same

def score (a : Profile) (s : Array F) (out : Output a) :=
  ∃ cm u v, Matches a s cm u ∧ Matches a s cm v ∧ u ≠ v ∧ out = (cells a u,cells a v)

structure Decoder (a : Profile) (W : Type) [Fintype W] where
  labels : W ↪ Word (bits W)
  cpu : Meter.Plan (ports W (format a))

namespace Decoder

variable {a : Profile} {W : Type} [Fintype W] (D : Decoder a W) (C : Strategy W)

def input (w t : W) := wire D.labels w t

def Computed (read : W → Array F) :=
  ∀ (w t : W) (G : Joint), ∃ tr, D.cpu.run (D.input w t) G = some tr ∧
    tr.log.length = 0 ∧ D.cpu.returns tr (cells a (read w),cells a (read t))

def cost := (pairCost router C).seq (D.cpu.reserve 0)

def BoundedRun (cap : Cost) :=
  ∀ (w t : W) (G : Joint), ∃ tr, D.cpu.run (D.input w t) G = some tr ∧
    tr.log.length = 0 ∧ ((pairCost router C).seq (D.cpu.actual 0 tr)).Fits cap

theorem resources :
    (D.cost C).calls = 2*C.calls ∧
    (D.cost C).time = (pairCost router C).time + (D.cpu.reserve 0).time ∧
    (D.cost C).width = max (pairCost router C).width (D.cpu.reserve 0).width := by
  refine ⟨?_,rfl,rfl⟩
  rw [cost,Cost.seq,(router_cost C).1]
  rfl

theorem bounded {read : W → Array F} (cpu : D.Computed read) : D.BoundedRun C (D.cost C) := by
  intro w t G
  obtain ⟨tr,run,empty,_⟩ := cpu w t G
  exact ⟨tr,run,empty,Cost.Fits.seq ⟨le_rfl,le_rfl,le_rfl⟩ (D.cpu.fits run empty.le)⟩

def game (s : Array F) :=
  pairRun router C (fun w t => D.cpu.success (score a s) (D.input w t))

end Decoder

def Limit (a : Profile) (s : Array F) (rate : Cost → ℝ) :=
  ∀ {W : Type} [Fintype W] (C : Strategy W) (D : Decoder a W) (cap : Cost),
    D.BoundedRun C cap → D.game C s ≤ rate cap

end Comparison

end Cryptix.CertiAkita.Direct.Tail.Replay
