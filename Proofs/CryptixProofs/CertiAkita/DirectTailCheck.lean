import CryptixProofs.CertiAkita.DirectTailCheckGrid

/-!
# Checking a measured packed-tail opening

This diagnostic takes the same public setup as the readout
predicate. It checks both lengths before forming a grid and
checks the weak coefficient range before the evaluation and
commitment. Setup derivation and authentication of the pending
claim are upstream obligations.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Check

open QuadField (E F p model)
open Reduction (Pending)
open Reduction.Projection (grid sum scale)

def third (a : Profile) (s u : Array F) (p : Pending) : Bool :=
  if p.point.length = Tail.variables a ∧ u.size = active a then
    weak u (2^53-1) && decide (p.value = rowSum a u (grid p.point)) &&
      decide (commit a s u = p.cm)
  else false

theorem value_iff (a : Profile) (u : Array F) (p : Pending)
    (len : p.point.length = Tail.variables a) (size : u.size = active a) :
    p.value = rowSum a u (grid p.point) ↔ Replay.Opened u p := by
  rw [Replay.Opened,← rowSum_eq a u p.point len size]
  exact ⟨congrArg model,fun eq => QuadField.model_injective eq⟩

theorem third_iff (a : Profile) (s u : Array F) (p : Pending) :
    third a s u p = true ↔
      p.point.length = Tail.variables a ∧ Replay.Matches a s p.cm u ∧ Replay.Opened u p := by
  rw [third,Replay.Matches]
  split
  · next fit =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,weak_tail,value_iff a u p fit.1 fit.2]
    exact ⟨fun h => ⟨fit.1,⟨fit.2,h.1.1,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨h.2.1.2.1,h.2.2⟩,h.2.1.2.2⟩⟩
  · next short =>
    exact ⟨fun h => Bool.noConfusion h,fun h => False.elim (short ⟨h.1,h.2.1.1⟩)⟩

end Cryptix.CertiAkita.Direct.Tail.Check
