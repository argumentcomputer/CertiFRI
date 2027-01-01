import CryptixProofs.CertiAkita.DirectProductRecovery

/-!
# Price of recovering the two arrays on the measured output

A failed recovery charge is taken on the continued executions only.
Every other observed discrepancy is paid either by an actual product,
range or line mark or by a conditional conflict on the shared setup.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Readout

variable {κ : Type} [ShellTape κ]

open QuadField (E F L)
open DigitCheck (Edge Shape Ready Ticket Register)
open Cryptix.CertiAkita.Direct.Sequential (Packet Surround Record Book Ran)
open ExtractRegistry (World Trial Samples Matches Conflict born mass marginal born_nonneg)
open TraceLine (Hash)
open Qrom (Prover probability xor)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable {W : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input)

def penalty :=
  mass T.prover T.queries (missing T front x) + conflicts T .first + conflicts T .second +
    budget T.queries

theorem measured (verifier : T.verifier = pipeline front) (room : 2*(2*T.radius) < QuadField.p) :
    probability T.prover xor T.queries (accepted T front x) ≤
      mass T.prover T.queries (recovered T front x) + penalty T front x := by
  have bound := combined x front (book T) T.input T.prover T.queries
  have charges := add_le_add (add_le_add (add_le_add
    (le_refl (mass T.prover T.queries (missing T front x)))
    (loss_bound T .first room)) (loss_bound T .second room)) bound
  refine le_trans ?_ (add_le_add le_rfl charges)
  rw [marginal,marginal]
  unfold mass Samples.loss
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have pos := born_nonneg T.prover T.queries ω
  have l := (samples T .first).charge_nonneg ω
  have r := (samples T .second).charge_nonneg ω
  by_cases hit : Lost x front (book T) (T.input ω.2.2.2) ω.1
  · rw [ite_eq_left hit]
    split_ifs <;> linarith only [pos,l,r]
  rw [ite_eq_right hit,add_zero]
  by_cases done : recovered T front x ω
  · rw [ite_eq_left done]
    split_ifs <;> linarith only [pos,l,r]
  rw [ite_eq_right done,zero_add]
  split
  · next ok => exact deficit T front x ω verifier ok done hit
  · split <;> linarith only [pos,l,r]

/-- Preserve correlations with the entire random oracle when moving
from the source prover to the candidate extraction experiment. -/
theorem transfer {V : Type} [Fintype V] (verifier : T.verifier = pipeline front)
    (room : 2*(2*T.radius) < QuadField.p) (A : Prover Space Digest64 V) (Q : ℕ)
    (project : W → V) (input : V → Packet) (later : V → Hash → TraceLine.Claim → Prop)
    (inEq : ∀ w, T.input w = input (project w)) (outEq : ∀ w, T.later w = later (project w)) :
    probability A xor Q (fun w H => (input w).x = x ∧
      ∃ c, Sequential.execute (pipeline front) (input w) H = some c ∧ later w H c) ≤
      mass T.prover T.queries (recovered T front x) + penalty T front x +
        ExtractRegistry.disturbance A Q T.prover T.queries project := by
  let P := fun w H => (input w).x = x ∧
    ∃ c, Sequential.execute (pipeline front) (input w) H = some c ∧ later w H c
  have eq : (fun w H => P (project w) H) = accepted T front x := by
    funext w H
    apply propext
    rw [accepted,inEq,outEq]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨c,run,after⟩
      obtain ⟨r,ok,rfl⟩ := Sequential.ran_iff.mp run
      exact ⟨r,ok,after⟩
    · rintro ⟨r,ok,after⟩
      exact ⟨r.output,Sequential.ran_iff.mpr ⟨r,ok,rfl⟩,after⟩
  have step := ExtractRegistry.compare A Q T.prover T.queries project P
  rw [eq] at step
  exact step.trans (add_le_add (measured T front x verifier room) le_rfl)

end Cryptix.CertiAkita.Direct.Product.Readout
