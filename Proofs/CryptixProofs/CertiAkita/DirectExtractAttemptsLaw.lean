import CryptixProofs.CertiAkita.DirectExtractAttemptsWindow

/-!
# Operational realization of the shared stopping law

The output distribution comes from fresh executions of the same
metered circuit on one physical oracle. A challenge with the same
signed slot as the cached digest is a failed attempt. The budget is
shared across the whole window, conditional on its original table.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Attempts

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Strategy keyWidth refreshTicks)
open Extract (Site Draw Replies)
open Shallow.ShellAdvantage.Shared (Delays count)
open scoped Classical

open Cryptix.CertiFRI.Oracle.Program (avg)
open Shallow.ShellAdvantage.Shared (within)

variable {W : Type} [Fintype W] (v : Site) (A : Strategy W) (C : Callback W) (H : Hash)

private def mass (P : W → Prop) (ψ : QState (ExtractMeter.Reg W)) (w : W) : ℝ :=
  ∑ x : Space, ∑ y : Digest64, ‖proj (fun a => P a.2.2) ψ (x,y,w)‖^2

def initialMass (w : W) : ℝ :=
  mass (fun w => C.result w H = true) (original A H) w

theorem initial_eq (w : W) :
    initialMass A C H w = Extract.anchor A.prover A.calls C.pass H w := by
  simp only [initialMass,Callback.result_eq,original_eq]
  rfl

def attemptMass (cache : Window v) (i : Fin v.width) (z : Draw W) : ℝ :=
  let G := adjusted v H cache i z.1
  let ψ := fresh v A H cache i z.1
  let event := fun w => changed v cache i z.1 = true ∧ C.result w G = true
  mass event ψ z.2 / Fintype.card Digest64

theorem attempt_eq (i : Fin v.width) (z : Draw W) :
    attemptMass v A C H (fill v H) i z =
      Extract.fresh A.prover A.calls v C.pass H i z := by
  by_cases same : QuadShell.draw z.1 = QuadShell.draw (H (v.addr i))
  · have reject : ¬ changed v (fill v H) i z.1 = true := by
      rw [changed_iff]
      exact fun h => h same
    simp only [attemptMass,mass,Extract.fresh,ite_eq_left same,proj,ite_eq_right
      (fun h : changed v (fill v H) i z.1 = true ∧ _ => reject h.1),
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,zero_div]
  · have distinct := (changed_iff v H i z.1).mpr same
    simp only [attemptMass,Extract.fresh,ite_eq_right same,distinct,true_and,adjusted_eq,
      fresh_eq,original_eq,Callback.result_eq]
    rfl

def chance (i : Fin v.width) : ℝ :=
  ∑ z : Draw W, attemptMass v A C H (fill v H) i z

theorem chance_eq :
    chance v A C H = Extract.chance A.prover A.calls v C.pass H := by
  funext i
  simp only [chance,attempt_eq,Extract.fresh_sum]

def collected (R : ℕ) :=
  avg fun G : Hash =>
    (∑ w, initialMass A C G w) * within R (chance v A C G)

theorem collected_eq (R : ℕ) :
    collected v A C R = Extract.neighbors A.prover A.calls v C.pass R := by
  simp only [collected,Extract.neighbors,initial_eq,Extract.anchor_sum,chance_eq]

theorem operational (R : ℕ) (pos : 0 < R) :
    A.probability Qrom.xor C.pass ≤ collected v A C R +
      (Extract.loss + 1/(R:ℝ))*Extract.occupied A.prover A.calls v C.pass := by
  rw [collected_eq]
  exact Extract.finite A.prover A.calls v C.pass R pos

/-- Retain the actual measured work words of the successful neighbors
as well as their stopping times. Earlier failures remain marginalized. -/
theorem retained (R : ℕ) :
    collected v A C R =
    avg fun G => ∑ d : Delays v.width R, ∑ w, ∑ zs,
      Extract.weight A.prover A.calls v C.pass G d w zs := by
  rw [collected_eq,Extract.law]

end Cryptix.CertiAkita.Direct.Attempts
