import CryptixProofs.CertiAkita.CoordinatePairOutcome

/-!
# One-coordinate recovery with a measured first response

Each distinct accepted pair contributes to exactly one of two events.
An input disagreement is charged to the deterministic matrix witness.
Otherwise the actual coordinate extractor supplies the selected block.
No conditioning on nonduplicated draws or successful postselection is
used in these probabilities.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair

open OuterAir
open FirstFold (Setup)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped Classical

variable {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket) (i : Fin 8)
  (U : Strategy S Seed Reply) (x : State S)

def blocks :=
  pairAvg i fun c d => U.event (check s t) (tape c d) x (Recovered s t i c d)

def matrix :=
  pairAvg i fun c d => U.event (check s t) (tape c d) x (Conflict s t i c d)

theorem partition (c : Seed) (a : Qrom.Word) :
    let d := replace i c a
    (if c i = d i then 0 else U.mass (check s t) (tape c d) x) =
      U.event (check s t) (tape c d) x (Recovered s t i c d) +
        U.event (check s t) (tape c d) x (Conflict s t i c d) := by
  intro d
  by_cases same : c i = d i
  · simp [Strategy.event,Recovered,Conflict,same]
  have cover := U.event_eq_mass (check s t) (tape c d) x
    (fun z => Recovered s t i c d z ∨ Conflict s t i c d z)
    (fun _ ok => outcome (a := a) same ok)
  rw [ite_eq_right same,←cover]
  unfold Strategy.event
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hit : Recovered s t i c d z
  · have no : ¬Conflict s t i c d z := fun h => h.2.1 hit.2.1
    simp [hit,no]
  · simp [hit]

theorem split : two s t i U x = blocks s t i U x + matrix s t i U x := by
  rw [two,blocks,matrix,←add]
  exact congrArg avg (funext fun c => congrArg avg (funext (partition s t i U x c)))

theorem recorded_le : recorded s t i U x ≤ oneShot s t U x := by
  rw [recorded,oneShot,←first i]
  refine mono i fun c d => ?_
  rw [Strategy.mass_succ]
  exact (Finset.sum_le_sum fun _ _ => U.mass_le _ _ _).trans_eq (U.record_sq (check s t) c x)

theorem bounds :
    0 ≤ blocks s t i U x ∧ 0 ≤ matrix s t i U x ∧
      blocks s t i U x + matrix s t i U x + oneShot s t U x / 2^128 ≤ oneShot s t U x := by
  rw [←split,←duplicate_exact,←recorded_split]
  have nn (c d : Seed) (P : Answers → Prop) : 0 ≤ U.event (check s t) (tape c d) x P :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  exact ⟨le_avg_of_le fun _ => le_avg_of_le fun _ => nn _ _ _,
    le_avg_of_le fun _ => le_avg_of_le fun _ => nn _ _ _,recorded_le s t i U x⟩

theorem extraction_branch {r : ℝ} (hr : 0 ≤ r) :
    3*r^2 * oneShot s t U x - 2*r^3 * ‖x‖^2 -
      (readGame s t i U x false - readGame s t i U x true) -
      oneShot s t U x / 2^128 - matrix s t i U x ≤ blocks s t i U x := by
  rw [sub_le_iff_le_add,←split]
  exact pair_branch s t i U x hr

theorem extraction (hx : ‖x‖^2 = 1) :
    (oneShot s t U x)^3 - advantage s t i U x - oneShot s t U x / 2^128 -
      matrix s t i U x ≤ blocks s t i U x := by
  rw [sub_le_iff_le_add,←split]
  exact pair_cube s t i U x hx

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair
