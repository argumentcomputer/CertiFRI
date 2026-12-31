import CryptixProofs.CertiAkita.CoordinateTapeReadout

/-!
# Averaged interactive extraction after a fixed fp128 opening prefix

Draw one uniform eight-word seed after the initial state has been
fixed. The nine controls are permutations of that seed. The coherent
bound pays four times the sum of the nine one-shot failure probabilities.
Recording the responses contributes the signed difference of a single
pair of readout games, averaged before taking the absolute value.

Neither the readout term nor the probability of a noncanonical grid
is assumed small. This experiment does not reprogram a hash oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track

open Fp128.QuadraticResponse (Response)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped Classical

private theorem avg_sub (f g : Seed → ℝ) :
    avg (fun c => f c - g c) = avg f - avg g := by
  rw [avg,avg,avg,Finset.sum_sub_distrib,sub_div]

private theorem avg_mul (r : ℝ) (f : Seed → ℝ) :
    avg (fun c => r * f c) = r * avg f := by
  rw [avg,avg,←Finset.mul_sum,mul_div_assoc]

private theorem avg_sum (f : Fin 9 → Seed → ℝ) :
    avg (fun c => ∑ i, f i c) = ∑ i, avg (f i) := by
  simp only [avg,Finset.sum_div]
  rw [Finset.sum_comm]

variable {S : Type} [Fintype S] (pub : Prefix)
  (U : Strategy S Seed Response) (x : State S)

def oneShot := avg fun c => ‖U.accept (check pub) c x‖ ^ 2
def opens := avg (openMass pub U x)
def recode := avg (recodeMass pub U x)
def readGame (read : Bool) := avg fun c => readout pub U x c read
def advantage := |readGame pub U x false - readGame pub U x true|

theorem uniform_accept (i : Fin 9) :
    avg (fun c => ‖U.accept (check pub) (probe c i) x‖^2) = oneShot pub U x :=
  marginal i (fun c => ‖U.accept (check pub) c x‖^2)

theorem baseline : avg (fun c => U.tapeBase (check pub) (probe c) x) =
    1 - 36 * (1 - oneShot pub U x) := by
  unfold Strategy.tapeBase
  let miss := fun i c => 1 - ‖U.accept (check pub) (probe c i) x‖^2
  have each (i : Fin 9) : avg (miss i) = 1 - oneShot pub U x := by
    unfold miss
    rw [avg_sub,avg_const,uniform_accept]
  rw [avg_sub,avg_const,avg_mul,avg_sum miss]
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

theorem average_identity :
    avg (fun c => ‖U.coherent (check pub) (List.ofFn (probe c)) x‖^2) =
      opens pub U x + recode pub U x +
        8 * (readGame pub U x false - readGame pub U x true) := by
  rw [congrArg avg (funext (identity pub U x)),avg_add,avg_add,avg_mul,avg_sub]
  rfl

theorem bounds (hx : ‖x‖^2 = 1) :
    (0 ≤ oneShot pub U x ∧ oneShot pub U x ≤ 1) ∧
    (0 ≤ opens pub U x ∧ 0 ≤ recode pub U x ∧ opens pub U x + recode pub U x ≤ 1) ∧
    (∀ read, 0 ≤ readGame pub U x read ∧ readGame pub U x read ≤ 1) := by
  constructor
  · exact ⟨le_avg_of_le fun _ => sq_nonneg _,
      avg_le_of_le fun _ => (U.accept_le _ _ _).trans_eq hx⟩
  constructor
  · rw [opens,recode,←avg_add]
    exact ⟨le_avg_of_le fun c => (mass_bounds pub U x c hx).1,
      le_avg_of_le fun c => (mass_bounds pub U x c hx).2.1,
      avg_le_of_le fun c => (mass_bounds pub U x c hx).2.2⟩
  · intro read
    exact ⟨le_avg_of_le fun c => (U.oneReadout_bounds _ (probe c) x read hx).1,
      avg_le_of_le fun c => (U.oneReadout_bounds _ (probe c) x read hx).2⟩

theorem extraction (hx : ‖x‖^2 = 1) :
    1 - 36 * (1 - oneShot pub U x) - 8 * advantage pub U x - recode pub U x ≤
      opens pub U x := by
  have h := avg_mono (fun c => U.tapeBase_le (check pub) (probe c) x hx)
  rw [baseline,average_identity] at h
  have read : readGame pub U x false - readGame pub U x true ≤ advantage pub U x :=
    le_abs_self _
  linarith only [h,read]

theorem common_basis (basis : ∀ c d, U.act c = U.act d) :
    advantage pub U x = 0 := by
  have eq : readGame pub U x false = readGame pub U x true :=
    congrArg avg (funext fun c => U.common_basis_equal (check pub) (probe c) x basis)
  rw [advantage,eq,sub_self,abs_zero]

end Cryptix.CertiAkita.Quantum.Track
