import CryptixProofs.CertiAkita.CoordinateAdaptiveAverage

/-!
# Replacing one challenge word independently

The first probe uses eight independent uniform words. The second
retains seven of them and resamples the indicated coordinate. At a
fixed value of the other coordinates the two remaining words are
independent, including their diagonal. In particular the average
inner product of two evaluations of the same vector-valued function
is nonnegative.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace

variable (i : Fin 8)

def replace (c : Seed) (a : Qrom.Word) : Seed := Function.update c i a

def pairAvg (f : Seed → Seed → ℝ) : ℝ :=
  avg fun c => avg fun a => f c (replace i c a)

def exchange (p : Seed × Qrom.Word) : Seed × Qrom.Word :=
  (replace i p.1 p.2,p.1 i)

theorem involutive : Function.Involutive (exchange i) := by
  rintro ⟨c,a⟩
  simp only [exchange,replace,Function.update_self,Function.update_idem,Function.update_eq_self]

theorem first (f : Seed → ℝ) : pairAvg i (fun c _ => f c) = avg f := by
  simp only [pairAvg,avg_const]

theorem second (f : Seed → ℝ) : pairAvg i (fun _ d => f d) = avg f := by
  let g := fun p : Seed × Qrom.Word => f p.1
  have eq := avg_equiv ((involutive i).toPerm _) g
  rw [avg_prod,avg_prod g] at eq
  exact eq.trans (first i f)

theorem independent (f : Seed → Seed → ℝ) :
    pairAvg i f = avg fun c => avg fun a => avg fun b => f (replace i c a) (replace i c b) := by
  have eq := second i (fun c => avg fun b => f c (replace i c b))
  unfold pairAvg replace at *
  simp only [Function.update_idem] at eq
  exact eq.symm

theorem add (f g : Seed → Seed → ℝ) :
    pairAvg i (fun c d => f c d + g c d) = pairAvg i f + pairAvg i g := by
  simp only [pairAvg,avg_add]

theorem sub (f g : Seed → Seed → ℝ) :
    pairAvg i (fun c d => f c d - g c d) = pairAvg i f - pairAvg i g := by
  simp only [pairAvg,avg,Finset.sum_sub_distrib,sub_div]

theorem mul (r : ℝ) (f : Seed → Seed → ℝ) :
    pairAvg i (fun c d => r * f c d) = r * pairAvg i f := by
  simp only [pairAvg,avg,←Finset.mul_sum,mul_div_assoc]

theorem mono {f g : Seed → Seed → ℝ} (h : ∀ c d, f c d ≤ g c d) :
    pairAvg i f ≤ pairAvg i g := avg_mono fun _ => avg_mono fun _ => h _ _

theorem diagonal (f : Seed → ℝ) :
    pairAvg i (fun c d => if c i = d i then f c else 0) = avg f / 2^128 := by
  unfold pairAvg
  have line (c : Seed) : avg (fun a => if c i = replace i c a i then f c else 0) =
      f c / 2^128 := by
    simp only [replace,Function.update_self,avg,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Qrom.Word,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [congrArg avg (funext line),avg,avg,←Finset.sum_div,div_right_comm]

theorem covariance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : Seed → H) : 0 ≤ pairAvg i (fun c d => inner ℝ (f d) (f c)) := by
  rw [independent]
  refine le_avg_of_le fun c => ?_
  let g := fun a => f (replace i c a)
  change 0 ≤ avg fun a => avg fun b => inner ℝ (g b) (g a)
  simp only [avg,←Finset.sum_div,←sum_inner,←inner_sum,real_inner_self_eq_norm_sq]
  positivity

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair
