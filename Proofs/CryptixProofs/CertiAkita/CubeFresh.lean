import CryptixProofs.CertiAkita.CubePower
import CryptixProofs.CertiAkita.CubeTape

/-!
# Repeated-word charge for the coherent cube

At any anchor, all later tests together retain at most the anchor's
accepting mass. For each direct neighbor independently of that mass,
the new word repeats the anchor word with probability exactly 2⁻¹²⁸.
The union bound over the eight axes needs no independence of the
prover's responses or of different tape positions.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

private theorem sum_avg {I T : Type} [Fintype I] [Fintype T] (g : I → T → ℝ) :
    avg (fun t => ∑ i, g i t) = ∑ i, avg (g i) := by
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]

theorem diagonal (c : Seed) (i : Axis) (a : ℝ) :
    avg (fun u : Coins axes => if c i = replacement axes u i then a else 0) =
      a / 2^128 := by
  rw [replacement_avg axes i (by simp [axes,Axis]) (fun w => if c i = w then a else 0)]
  simp only [avg,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Qrom.Word,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

theorem charge (c : Seed) {a : ℝ} (pos : 0 ≤ a) :
    avg (fun u : Coins axes => if Fresh axes c u then 0 else a) ≤ 8 * a / 2^128 := by
  let loss := fun (i : Axis) (u : Coins axes) =>
    if c i = replacement axes u i then a else 0
  have nn (i : Axis) (u : Coins axes) : 0 ≤ loss i u := by unfold loss; split <;> first | exact pos | exact le_rfl
  have each (i : Axis) : avg (loss i) = a / 2^128 := diagonal c i a
  have bound (u : Coins axes) : (if Fresh axes c u then 0 else a) ≤ ∑ i, loss i u := by
    split
    · exact Finset.sum_nonneg fun i _ => nn i u
    next missed =>
      unfold Fresh at missed
      obtain ⟨i,h⟩ := not_forall.mp missed
      have eq : c i = replacement axes u i := not_not.mp h
      have term : loss i u = a := ite_eq_left eq
      exact term.symm.le.trans (Finset.single_le_sum (fun j _ => nn j u) (Finset.mem_univ i))
  refine (avg_mono bound).trans_eq ?_
  rw [sum_avg loss]
  simp only [each,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Axis,Fintype.card_fin,Nat.cast_ofNat,
    mul_div_assoc]

open OuterAir
open FirstFold (Setup)

variable {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket)
  (U : Strategy S Seed Reply) (x : State S)

def retained := avg fun c => avg fun u : Coins axes =>
  if Fresh axes c u then ‖U.coherent (check s t) (half axes c u) x‖^2 else 0

theorem start_bound (c : Seed) (u : Coins axes) :
    ‖U.coherent (check s t) (half axes c u) x‖^2 ≤ ‖U.accept (check s t) c x‖^2 := by
  obtain ⟨cs,h⟩ := (starts axes c u).2
  rw [h]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (contract_sequence (U.accept (check s t)) (U.accept_orthogonal _) cs _)

private theorem single (c : Seed) :
    avg (fun u : Coins axes => ‖U.coherent (check s t) (half axes c u) x‖^2) ≤
    avg (fun u : Coins axes =>
      if Fresh axes c u then ‖U.coherent (check s t) (half axes c u) x‖^2 else 0) +
        8 * ‖U.accept (check s t) c x‖^2 / 2^128 := by
  refine le_trans ?_ (add_le_add le_rfl (charge c (sq_nonneg _)))
  rw [←avg_add]
  refine avg_mono fun u => ?_
  split
  · rw [add_zero]
  · rw [zero_add]; exact start_bound s t U x c u

theorem repeat_bound :
    coherent s t U x axes ≤ retained s t U x + 8 * oneShot s t U x / 2^128 := by
  have h := avg_mono (single s t U x)
  rw [avg_add] at h
  have eq (f : Seed → ℝ) : avg (fun c => 8 * f c / 2^128) = 8 * avg f / 2^128 := by
    unfold avg
    rw [←Finset.sum_div,←Finset.mul_sum,div_right_comm,mul_div_assoc]
  rw [eq] at h
  exact h

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
