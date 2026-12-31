import CryptixProofs.CertiAkita.Cube

/-!
# Conditional independence at one internal node

The two lower tapes are independent uniform draws. The two seeds
keep seven common coordinates and have independent words on the
selected axis. The covariance inequality includes the diagonal.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

section Independent

variable {T : Type} [Fintype T] (i : Axis)

def joint (f : Seed → T → Seed → T → ℝ) :=
  Pair.pairAvg i fun c d => avg fun l => avg fun r => f c l d r

theorem joint_mono {f g : Seed → T → Seed → T → ℝ}
    (h : ∀ c l d r, f c l d r ≤ g c l d r) : joint i f ≤ joint i g :=
  Pair.mono i fun c d => avg_mono fun l => avg_mono fun r => h c l d r

theorem joint_add (f g : Seed → T → Seed → T → ℝ) :
    joint i (fun c l d r => f c l d r + g c l d r) = joint i f + joint i g := by
  simp only [joint,avg_add,Pair.add]

theorem joint_sub (f g : Seed → T → Seed → T → ℝ) :
    joint i (fun c l d r => f c l d r - g c l d r) = joint i f - joint i g := by
  simp only [joint,Pair.pairAvg,avg,Finset.sum_sub_distrib,sub_div]

theorem joint_mul (a : ℝ) (f : Seed → T → Seed → T → ℝ) :
    joint i (fun c l d r => a * f c l d r) = a * joint i f := by
  simp only [joint,Pair.pairAvg,avg,←Finset.mul_sum,mul_div_assoc]

variable [Nonempty T]

theorem joint_left (f : Seed → T → ℝ) :
    joint i (fun c l _ _ => f c l) = avg (fun c => avg (f c)) := by
  simp only [joint,avg_const,Pair.first]

theorem joint_right (f : Seed → T → ℝ) :
    joint i (fun _ _ d r => f d r) = avg (fun d => avg (f d)) := by
  simp only [joint,avg_const,Pair.second]

theorem joint_const (a : ℝ) : joint (T := T) i (fun _ _ _ _ => a) = a := by
  rw [joint_left i (fun (_ : Seed) (_ : T) => a),avg_const,avg_const]

omit [Nonempty T] in
theorem covariance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : Seed → T → H) :
    0 ≤ joint i (fun c l d r => inner ℝ (f d r) (f c l)) := by
  rw [joint,Pair.independent]
  refine le_avg_of_le fun c => ?_
  simp only [avg,←Finset.sum_div,←sum_inner,←inner_sum,real_inner_self_eq_norm_sq]
  positivity

end Independent

theorem joint_step (i : Axis) (ds : List Axis)
    (f : Seed → Coins ds → Seed → Coins ds → ℝ) :
    joint i f =
      avg fun c => avg fun u : Coins (i :: ds) =>
        let v : Qrom.Word × Coins ds × Coins ds := u
        f c v.2.1 (Pair.replace i c v.1) v.2.2 := by
  unfold joint Pair.pairAvg
  simp only [coins_avg]

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
