import CryptixProofs.CertiAkita.CubeOutcomeRecorded
import CryptixProofs.CertiAkita.CubeReadout

/-!
# Joint grid extraction on the measured recursive tape

Each event averages over the original seed and all recursive coins.
Nonfresh tapes contribute zero, without resampling. The exponent
6,561 is the cost of the eight successive cubic estimates. There are
3,281 measured probes and 3,280 nonterminal readout locations. This
is a finite interactive bound with explicit losses.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open OuterAir Paired.Pinned
open FirstFold (Setup)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped Classical

variable {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket)
  (U : Strategy S Seed Reply) (x : State S)

def report (P : Seed → Coins axes → Log → Prop) :=
  avg fun c => avg fun u : Coins axes =>
    if Fresh axes c u then U.event (check s t) (tape c u) x (P c u) else 0

def opens := report s t U x (Opened s t)
def recode := report s t U x Recode
def matrix := report s t U x (Conflict s t)

attribute [local irreducible] tape Fresh Strategy.mass Strategy.path Strategy.event

theorem recorded_split :
    recorded s t U x = opens s t U x + recode s t U x + matrix s t U x := by
  unfold recorded opens recode matrix report
  rw [←avg_add,←avg_add]
  apply congrArg avg
  funext c
  rw [←avg_add,←avg_add]
  apply congrArg avg
  funext u
  split
  · exact accepted_mass s t U x c u ‹_›
  · simp only [add_zero]

theorem report_eq {P Q : Seed → Coins axes → Log → Prop}
    (same : ∀ c u, Fresh axes c u → ∀ z, (∀ j, check s t (tape c u j) (z j)) →
      (P c u z ↔ Q c u z)) :
    report s t U x P = report s t U x Q := by
  refine congrArg avg (funext fun c => congrArg avg (funext fun u => ?_))
  by_cases f : Fresh axes c u
  · simp only [ite_eq_left f,Strategy.event]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases zero : U.path (check s t) (tape c u) z x = 0
    · simp [zero]
    · simp only [same c u f z (U.path_valid _ _ _ _ zero)]
  · simp only [ite_eq_right f]

theorem opens_eq :
    opens s t U x = report s t U x (fun c u z =>
      ∃ g, extract s c u z = some (.inl g) ∧ Fp128.commit s g = t.1.cm ∧
        t.1.value = eval t.1.point.coords (packed 9 (asTrace g))) := by
  apply report_eq
  intro c u f z ok
  constructor
  · intro hit
    obtain ⟨g,run,cm,_,_,value⟩ := hit.grid f
    exact ⟨g,run,cm,value⟩
  · rintro ⟨g,run,_⟩
    rcases outcome f ok with yes|bad|conflict
    · exact yes
    · cases run.symm.trans (bad.failed f)
    · obtain ⟨w,read,_⟩ := conflict.selected f
      cases Option.some.inj (run.symm.trans read)

theorem recode_eq :
    recode s t U x = report s t U x (fun c u z => extract s c u z = none) :=
  report_eq s t U x fun _ _ f _ ok => (failed_iff f ok).symm

theorem matrix_eq :
    matrix s t U x = report s t U x (fun _ _ z =>
      MatrixWitness.Success s (matrixOutput s (project z))) :=
  report_eq s t U x fun _ _ f _ ok => conflict_iff f ok

theorem report_nonneg (P : Seed → Coins axes → Log → Prop) : 0 ≤ report s t U x P := by
  refine le_avg_of_le fun c => le_avg_of_le fun u => ?_
  split
  · rw [Strategy.event]
    exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  · exact le_rfl

theorem grid_bounds : 0 ≤ opens s t U x ∧ 0 ≤ recode s t U x ∧ 0 ≤ matrix s t U x ∧
    opens s t U x + recode s t U x + matrix s t U x ≤ ‖x‖^2 := by
  rw [←recorded_split]
  refine ⟨report_nonneg _ _ _ _ _,report_nonneg _ _ _ _ _,report_nonneg _ _ _ _ _,?_⟩
  refine avg_le_of_le fun c => avg_le_of_le fun u => ?_
  split
  · exact U.mass_le _ _ _
  · exact sq_nonneg _

theorem grid_identity :
    retained s t U x = opens s t U x + recode s t U x + matrix s t U x +
      3280 * (readGame s t U x false - readGame s t U x true) := by
  rw [readout_identity,recorded_split]

theorem grid_signed (unit : ‖x‖^2 = 1) :
    (oneShot s t U x)^6561 - 8 * oneShot s t U x / 2^128 -
      3280 * (readGame s t U x false - readGame s t U x true) -
      matrix s t U x - recode s t U x ≤ opens s t U x := by
  rw [sub_le_iff_le_add,sub_le_iff_le_add,sub_le_iff_le_add,sub_le_iff_le_add,←recorded_split]
  exact signed s t U x unit

theorem grid_lower (unit : ‖x‖^2 = 1) :
    (oneShot s t U x)^6561 - 8 * oneShot s t U x / 2^128 -
      3280 * advantage s t U x - matrix s t U x - recode s t U x ≤ opens s t U x := by
  rw [sub_le_iff_le_add,sub_le_iff_le_add,sub_le_iff_le_add,sub_le_iff_le_add,←recorded_split]
  exact extraction s t U x unit

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
