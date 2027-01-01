import CryptixProofs.CertiAkita.DirectControlOracle
import CryptixProofs.CertiAkita.DirectForkRuntime

/-!
# Admission and the retained seed

The bounded reader runs on the same table as its prover. Its output
captures all lane digests in the anchor, so an attempted replacement
can use the original answer without another physical call.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical
open Fork.Tail (Index width Output Replies Cache Calls Selector Accepted cacheOf cache_lane
  controllerMass pack atSeed chance fresh addr replace)
open Direct.Tail.Replay (Route)
open Fork.Tail.Budget (atom failed accepted)
open QuadField (F)

abbrev Ticket (a : Profile) := Digest64 × (Index a → Digest64)
abbrev Verdict (a : Profile) (W : Type) := W × Option (Ticket a)

def ticket (a : Profile) (H : Hash) (d : Digest64) : Ticket a :=
  (d,Fork.Tail.cache a d H)

def view (a : Profile) (c : Cache) : Ticket a := (c.seed,fun i => c.lanes[i.val]!)

theorem view_cache (a : Profile) (H : Hash) (d : Digest64) :
    view a (cacheOf a H d) = ticket a H d :=
  Prod.ext rfl (funext (cache_lane a H d))

structure Judge {W : Type} (a : Profile) (seed : Selector W) (P : W → Hash → Prop) (q : ℕ) where
  query : W → Calls (Option Cache)
  bound : ∀ w, (query w).QueryBound q
  correct : ∀ w H c, (query w).run H = some c ↔ P w H ∧ cacheOf a H (seed w H) = c

def reader {W : Type} (r : Route W) (x : Input) (s : Array F)
    (later : Fork.Tail.Later W) (L : ℕ)
    (exec : ∀ w p H, (later w p).run H = true ↔ r.later w H p)
    (bound : ∀ w p, (later w p).QueryBound L) :
    Judge x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s) (1592+L) where
  query := Fork.Tail.admissionCache r x s later
  bound := Fork.Tail.admissionCache_bound r x s later bound
  correct := Fork.Tail.admissionCache_iff r x s later exec

variable {W : Type} {a : Profile} {seed : Selector W} {P : W → Hash → Prop} {q : ℕ}
    (j : Judge a seed P q)

def Judge.out (w : W) (H : Hash) : Option (Ticket a) :=
  ((j.query w).run H).map (view a)

theorem Judge.out_eq (w : W) (H : Hash) :
    j.out w H = if P w H then some (ticket a H (seed w H)) else none := by
  unfold Judge.out
  by_cases yes : P w H
  · rw [(j.correct w H _).mpr ⟨yes,rfl⟩,Option.map_some,view_cache,ite_eq_left yes]
  rw [ite_eq_right yes]
  cases run : (j.query w).run H with
  | none => rfl
  | some c => exact False.elim (yes ((j.correct w H c).mp run).1)

variable [Fintype W] (C : Strategy W)

def issued : Law Unit (Verdict a W) :=
  fun _ H f => expect C H (fun w => f (w,j.out w H))

theorem can_issue : Can (C.calls+q) (issued j C) := by
  have prep := Can.strategy (fun _ : Unit => C) (q:=C.calls) (fun _ => rfl)
  have run := can_oracle_map (fun i : Unit × W => j.query i.2)
    (fun i => j.bound i.2) (fun i out => (i.2,out.map (view a)))
  exact prep.thenDo run

end Cryptix.CertiAkita.Direct.Control
