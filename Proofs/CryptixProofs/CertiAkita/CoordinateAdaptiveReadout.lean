import CryptixProofs.CertiAkita.CoordinateAdaptiveOutcome

/-!
# Exact recording accounting with adaptive B inputs

The mismatch term is exactly the accepted mass in which the
deterministic comparison algorithm returns a witness satisfying the
setup's matrix relation. All outcomes use the same nine probes,
quantum workspace and readout of both the blocks and the response.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive

open OuterAir Paired.Pinned
open FirstFold (Setup)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped Classical

variable {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket)
  (U : Strategy S Seed Reply) (x : State S)

def opens := avg fun c => U.event (check s t) (probe c) x (Opened s t c)
def recode := avg fun c => U.event (check s t) (probe c) x (Recode c)
def matrix := avg fun c => U.event (check s t) (probe c) x (Conflict s t c)

def readGame (read : Bool) :=
  avg fun c => U.oneReadout (check s t) (probe c) x read

def advantage := |readGame s t U x false - readGame s t U x true|

theorem matrix_eq :
    matrix s t U x = avg fun c => U.event (check s t) (probe c) x
      (fun z => MatrixWitness.Success s (matrixOutput s z)) := by
  refine congrArg avg (funext fun c => Finset.sum_congr rfl fun z _ => ?_)
  by_cases zero : U.path (check s t) (probe c) z x = 0
  · simp [zero]
  · simp only [conflict_iff (U.path_valid _ _ _ _ zero)]

theorem accepted_mass (c : Seed) :
    U.mass (check s t) (probe c) x =
      U.event (check s t) (probe c) x (Opened s t c) +
      U.event (check s t) (probe c) x (Recode c) +
      U.event (check s t) (probe c) x (Conflict s t c) := by
  have cover := U.event_eq_mass (check s t) (probe c) x
    (fun z => Opened s t c z ∨ Recode c z ∨ Conflict s t c z) (fun _ ok => outcome ok)
  rw [←cover]
  unfold Strategy.event
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have stable (same : mismatch z = none) : ¬Conflict s t c z := by
    rintro ⟨i,hit,_⟩
    rw [same] at hit
    cases hit
  by_cases good : Opened s t c z
  · have no : ¬Recode c z := fun bad => Track.disjoint _ _ _ good.2 bad.2
    simp [good,no,stable good.1]
  by_cases bad : Recode c z
  · simp [good,bad,stable bad.1]
  · simp [good,bad]

theorem recorded :
    avg (fun c => U.mass (check s t) (probe c) x) =
      opens s t U x + recode s t U x + matrix s t U x := by
  rw [congrArg avg (funext (accepted_mass s t U x)),avg_add,avg_add]
  rfl

theorem probabilities (hx : ‖x‖^2 = 1) :
    (0 ≤ oneShot s t U x ∧ oneShot s t U x ≤ 1) ∧
    (∀ read, 0 ≤ readGame s t U x read ∧ readGame s t U x read ≤ 1) ∧
    0 ≤ opens s t U x ∧ 0 ≤ recode s t U x ∧ 0 ≤ matrix s t U x ∧
      opens s t U x + recode s t U x + matrix s t U x ≤ 1 := by
  rw [←recorded]
  have positive (c : Seed) (P : History → Prop) :
      0 ≤ U.event (check s t) (probe c) x P :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  exact ⟨⟨le_avg_of_le fun _ => sq_nonneg _,
      avg_le_of_le fun _ => (U.accept_le _ _ _).trans_eq hx⟩,
    fun read => ⟨le_avg_of_le fun c => (U.oneReadout_bounds _ (probe c) x read hx).1,
      avg_le_of_le fun c => (U.oneReadout_bounds _ (probe c) x read hx).2⟩,
    le_avg_of_le fun c => positive c _,le_avg_of_le fun c => positive c _,
    le_avg_of_le fun c => positive c _,
    avg_le_of_le fun _ => (U.mass_le _ _ _).trans_eq hx⟩

theorem common_basis (basis : ∀ c d, U.act c = U.act d) :
    advantage s t U x = 0 := by
  have eq : readGame s t U x false = readGame s t U x true :=
    congrArg avg (funext fun c => U.common_basis_equal (check s t) (probe c) x basis)
  rw [advantage,eq,sub_self,abs_zero]

end Cryptix.CertiAkita.Quantum.Track.Adaptive
