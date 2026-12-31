import CryptixProofs.CertiAkita.CubeReadout

/-!
# Probability ranges of the recorded cube and readout comparison

The abort on a repeated direct word contributes zero in both games.
The readout advantage is the absolute difference after averaging.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

open OuterAir
open FirstFold (Setup)

private theorem interval {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ}
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ avg f ∧ avg f ≤ 1 :=
  ⟨le_avg_of_le fun i => (h i).1,avg_le_of_le fun i => (h i).2⟩

variable {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket)
  (U : Strategy S Seed Reply) (x : State S)

attribute [local irreducible] Strategy.mass Strategy.oneReadout tape Fresh

theorem recorded_bounds (unit : ‖x‖^2 = 1) :
    0 ≤ recorded s t U x ∧ recorded s t U x ≤ 1 := by
  unfold recorded
  refine interval fun c => interval fun u => ?_
  split
  · exact ⟨U.mass_nonneg _ _ _,(U.mass_le _ _ _).trans_eq unit⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem read_bounds (unit : ‖x‖^2 = 1) (read : Bool) :
    0 ≤ readGame s t U x read ∧ readGame s t U x read ≤ 1 := by
  unfold readGame
  refine interval fun c => interval fun u => ?_
  split
  · exact U.oneReadout_bounds (check s t) (tape c u) x read unit
  · exact ⟨le_rfl,zero_le_one⟩

theorem advantage_bounds (unit : ‖x‖^2 = 1) :
    0 ≤ advantage s t U x ∧ advantage s t U x ≤ 1 := by
  obtain ⟨a,b⟩ := read_bounds s t U x unit false
  obtain ⟨c,d⟩ := read_bounds s t U x unit true
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [a,d],by linarith only [b,c]⟩⟩

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
