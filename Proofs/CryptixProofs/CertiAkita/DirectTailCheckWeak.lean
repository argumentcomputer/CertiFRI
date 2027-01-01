import CryptixProofs.CertiAkita.DirectTailReadout

/-!
# Executable centered coefficient scan for observed tail arrays

The scan visits only stored field elements. All positions beyond
the last entry read as zero in the mathematical commitment.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Check

open QuadField (E F p model)
open Reduction (Pending)
open Reduction.Projection (grid sum scale)

def weak (u : Array F) (bound : ℕ) : Bool :=
  u.all fun x => decide (min x.val (p-x.val) ≤ bound)

private theorem centered (x : F) : min x.val (p-x.val) = (QuadField.scalar x).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  rfl

theorem weak_live (u : Array F) (bound : ℕ) :
    weak u bound = true ↔ ∀ i, i < u.size → Sum.magnitude u i ≤ bound := by
  simp only [weak,Array.all_eq_true,decide_eq_true_eq,centered]
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [Array.getElem_eq_getD 0,Sum.magnitude]

theorem weak_iff (u : Array F) (bound : ℕ) :
    weak u bound = true ↔ ExtractRegistry.Bounded bound u := by
  rw [weak_live]
  constructor
  · intro ok i
    by_cases live : i < u.size
    · exact ok i live
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),Option.getD_none,
      QuadField.scalar_zero,ZMod.valMinAbs_zero]
    exact Nat.zero_le _
  · exact fun ok i _ => ok i

theorem weak_tail (u : Array F) : weak u (2^53-1) = true ↔ Sum.Weak u :=
  weak_live u (2^53-1)

end Cryptix.CertiAkita.Direct.Tail.Check
