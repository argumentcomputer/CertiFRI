import CryptixProofs.CertiAkita.CoordinateAdaptiveReadout

/-!
# Nine-probe adaptive extraction, including subnormalized states

The weight of a branch is its squared norm. The estimate does not
divide by that weight, so it also holds for a zero or postselected
branch. The readout comparison measures the complete reply, including
the inputs to B. Its difference is averaged before taking an absolute
value. The matrix and recoding probabilities stay explicit.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive

open OuterAir
open FirstFold (Setup)
open Cryptix.CertiFRI.Oracle.Program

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

variable {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket)
  (U : Strategy S Seed Reply) (x : State S)

theorem uniform_accept (i : Fin 9) :
    avg (fun c => ‖U.accept (check s t) (probe c i) x‖^2) = oneShot s t U x :=
  marginal i (fun c => ‖U.accept (check s t) c x‖^2)

theorem coherent_bound :
    ‖x‖^2 - 36 * (‖x‖^2 - oneShot s t U x) ≤
      avg (fun c => ‖U.coherent (check s t) (List.ofFn (probe c)) x‖^2) := by
  let miss := fun i c => ‖x‖^2 - ‖U.accept (check s t) (probe c i) x‖^2
  have each (i : Fin 9) : avg (miss i) = ‖x‖^2 - oneShot s t U x := by
    unfold miss
    rw [avg_sub,avg_const,uniform_accept]
  have base (c : Seed) : ‖x‖^2 - 4 * ∑ i, miss i c ≤
      ‖U.coherent (check s t) (List.ofFn (probe c)) x‖^2 := by
    have h := union_bound (U.accept (check s t)) (U.accept_orthogonal _) x (List.ofFn (probe c))
    simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,
      residual_sq _ (U.accept_orthogonal _)] at h
    exact sub_le_comm.mp h
  refine le_trans ?_ (avg_mono base)
  rw [avg_sub,avg_const,avg_mul,avg_sum miss]
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem average_identity :
    avg (fun c => ‖U.coherent (check s t) (List.ofFn (probe c)) x‖^2) =
      opens s t U x + recode s t U x + matrix s t U x +
        8 * (readGame s t U x false - readGame s t U x true) := by
  have each (c : Seed) :
      ‖U.coherent (check s t) (List.ofFn (probe c)) x‖^2 =
        U.mass (check s t) (probe c) x +
          8 * (U.oneReadout (check s t) (probe c) x false -
            U.oneReadout (check s t) (probe c) x true) := by
    have h := U.oneReadout_difference (check s t) (probe c) x
    rw [Nat.cast_ofNat] at h
    exact sub_eq_iff_eq_add'.mp h
  rw [congrArg avg (funext each),avg_add,recorded,avg_mul,avg_sub]
  rfl

theorem extraction_signed :
    ‖x‖^2 - 36 * (‖x‖^2 - oneShot s t U x) -
      8 * (readGame s t U x false - readGame s t U x true) -
      recode s t U x - matrix s t U x ≤ opens s t U x := by
  have h := coherent_bound s t U x
  rw [average_identity] at h
  linarith only [h]

theorem extraction_subnormalized :
    ‖x‖^2 - 36 * (‖x‖^2 - oneShot s t U x) - 8 * advantage s t U x -
      recode s t U x - matrix s t U x ≤ opens s t U x := by
  have read : readGame s t U x false - readGame s t U x true ≤ advantage s t U x :=
    le_abs_self _
  linarith only [extraction_signed s t U x,read]

theorem extraction (hx : ‖x‖^2 = 1) :
    1 - 36 * (1 - oneShot s t U x) - 8 * advantage s t U x -
      recode s t U x - matrix s t U x ≤ opens s t U x := by
  simpa only [hx] using extraction_subnormalized s t U x

end Cryptix.CertiAkita.Quantum.Track.Adaptive
