import CryptixProofs.CertiAkita.V7TailSet
import CryptixProofs.CertiAkita.V7TailBalanced

/-!
# The uniform 24-block v7 query experiment

The first word supplies the work answer. Words one through the
query count supply the indices, in order. We project the first q
coordinates of the existing 187-index reader, covering q ≤ 187.
The row is uniform only in the counting experiment. We also prove
a pointwise characterization given an observed row, with no law
assumed for that row.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.TailSet

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Oracle (FractionLE Balanced)
open DrawPins (Rows)
open PcsStep (Run Frame)
open Qrom.Chain (Row)
open scoped Classical

variable (u : Run) (com : Rows)

def extract (q : u.P.queries ≤ 187) (row : Row 23) : Fin (2^28) × Indices u :=
  let x := Tail.projection u.P.n row
  (x.1,fun i => x.2 (Fin.castLE q i))

def hits (q : u.P.queries ≤ 187) (row : Row 23) := paid u com 28 (extract u q row)

def miss (θ : ℝ) (q : u.P.queries ≤ 187) (row : Row 23) :=
  u.pending com θ u.P.rounds ∧ hits u com q row

theorem projection (width : u.P.n ≤ 32) (q : u.P.queries ≤ 187) :
    Balanced (extract u q) := by
  have take : Balanced (fun xs : Fin 187 → Fin (2^u.P.n) =>
      fun i => xs (Fin.castLE q i)) :=
    Balanced.precomp_injective (Fin.castLE_injective q)
  exact (Balanced.id.prodMap take).comp (Tail.balanced width)

/-- Replace the index vector alone. The committed rows, opening
statement, tensor and fold challenges, and terminal polynomial are fixed. -/
def redraw (xs : Indices u) : Run := { u with idx := fun i => (xs i).val }

theorem fixed (xs : Indices u) :
    (redraw u xs).accepting com = u.accepting com := rfl

theorem experiment (θ : ℝ) (q : u.P.queries ≤ 187) (row : Row 23) :
    miss u com θ q row ↔
      (extract u q row).1.val = 0 ∧ (redraw u (extract u q row).2).QueryMiss com θ := by
  have eq := observed (u := redraw u (extract u q row).2) (com := com) (θ := θ)
    (fun i => ((extract u q row).2 i).isLt)
  rw [eq]
  exact and_left_comm

variable {u com} {θ : ℝ}

theorem word_rate (h : u.pending com θ u.P.rounds) (width : u.P.n ≤ 32)
    (q : u.P.queries ≤ 187) :
    FractionLE (hits u com q) (θ ^ u.P.queries / 2^28) :=
  (work28 h).comap (projection u width q)

/-- The event itself checks the invariant, so contexts in which
it does not hold never contribute. -/
theorem miss_rate (nonneg : 0 ≤ θ) (width : u.P.n ≤ 32) (q : u.P.queries ≤ 187) :
    FractionLE (miss u com θ q) (θ ^ u.P.queries / 2^28) := by
  by_cases h : u.pending com θ u.P.rounds
  · exact (word_rate h width q).mono_left fun _ bad => bad.2
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun _ bad => (h bad.1).elim

theorem word_iff {row : Row 23} (q : u.P.queries ≤ 187)
    (work : (Tail.projection u.P.n row).1.val = 0)
    (align : ∀ i, u.idx i = ((Tail.projection u.P.n row).2 (Fin.castLE q i)).val) :
    u.QueryMiss com θ ↔ miss u com θ q row := by
  have eq : redraw u (extract u q row).2 = u := by
    have e : (fun i => ((extract u q row).2 i).val) = u.idx :=
      funext fun i => (align i).symm
    rw [redraw,e]
  rw [experiment,eq]
  exact (and_iff_right work).symm

theorem raw_iff {row : Row 23} (q : u.P.queries ≤ 187)
    (work : (Tail.word row 0).toNat % 2^28 = 0)
    (align : ∀ i, u.idx i = (Tail.wordAt row (Fin.castLE q i)).toNat % 2^u.P.n) :
    u.QueryMiss com θ ↔ miss u com θ q row :=
  word_iff q work align

variable {s : Schedule} {f : Frame} {ok : f.Shape}

theorem height (ok : f.Shape) : (f.actual ok).P.n ≤ 32 :=
  (f.geometry ok).2.1

theorem word_cap (ad : s.Admits f.params)
    (h : (f.actual ok).pending com s.theta (f.actual ok).P.rounds)
    (q : f.params.numQueries ≤ 187) :
    FractionLE (hits (f.actual ok) com q) allowance :=
  (admitted28 ad h).comap (projection _ (height ok) q)

theorem miss_cap (ad : s.Admits f.params) (ok : f.Shape) (q : f.params.numQueries ≤ 187) :
    FractionLE (miss (f.actual ok) com s.theta q) allowance := by
  have bound := ad.query
  rw [ad.2.2.2.1] at bound
  exact (miss_rate s.theta_range.1.le (height ok) q).mono_right bound

end Cryptix.CertiAkita.V7.TailSet
