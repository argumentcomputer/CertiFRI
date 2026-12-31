import CryptixProofs.CertiAkita.Measurement
import CryptixProofs.CertiFRI.Theory.Oracle.Program

/-!
# Two measurements with different decoded challenges

A usable pair must differ after decoding the slot. Remove the mass of
equal slots in the inner product before squaring. The threshold in the
resulting cubic is the slot probability itself. Nothing requires the
prover to respond identically to digests decoding to the same slot.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.DistinctProbe

open Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

variable {C K : Type} [Fintype C]

def both (f : C → C → ℝ) := avg fun c => avg (f c)

theorem sub (f g : C → C → ℝ) :
    both (fun c d => f c d - g c d) = both f - both g := by
  simp only [both,avg,Finset.sum_sub_distrib,sub_div]

theorem mul (a : ℝ) (f : C → C → ℝ) :
    both (fun c d => a * f c d) = a * both f := by
  simp only [both,avg,← Finset.mul_sum,mul_div_assoc]

theorem swap (f : C → C → ℝ) :
    both (fun c d => f d c) = both f := by
  simp only [both,avg,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem right [Nonempty C] (f : C → ℝ) : both (fun _ d => f d) = avg f := avg_const _

theorem left [Nonempty C] (f : C → ℝ) : both (fun c _ => f c) = avg f := by
  simp only [both,avg_const]

theorem mono {f g : C → C → ℝ} (le : ∀ c d, f c d ≤ g c d) :
    both f ≤ both g := avg_mono fun c => avg_mono (le c)

variable (key : C → K) {δ : ℝ}
  (rare : ∀ c, avg (fun d => if key c = key d then (1:ℝ) else 0) ≤ δ)

def penalty (u : C → ℝ) (c d : C) := if key c = key d then u c else 0

include rare in
theorem penalty_bound (u : C → ℝ) (hu : ∀ c, 0 ≤ u c) :
    both (penalty key u) ≤ δ * avg u := by
  have scale (v : C → ℝ) (t : ℝ) : avg (fun c => t * v c) = t * avg v := by
    rw [avg,avg,← Finset.mul_sum,mul_div_assoc]
  rw [← scale]
  apply avg_mono
  intro c
  have h := mul_le_mul_of_nonneg_left (rare c) (hu c)
  rw [← scale,mul_comm _ δ] at h
  unfold penalty
  simpa only [mul_ite,mul_one,mul_zero] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : C → H → H) (ortho : ∀ c x y, inner ℝ (P c x) (y - P c y) = 0)

def coherent (x : H) :=
  both fun c d => if key c = key d then 0 else ‖P d (P c x)‖^2

include ortho

omit [Fintype C] in
private theorem component (c : C) (x y : H) :
    inner ℝ (P c x) y = inner ℝ (P c x) (P c y) := by
  have h := ortho c x y
  rw [inner_sub_right] at h
  exact sub_eq_zero.mp h

omit [Fintype C] in
private theorem step (x : H) {r : ℝ} (hr : 0 ≤ r) (c d : C) :
    2*r * inner ℝ (P d x) (P c x) - r^2 * ‖P d x‖^2 -
      r * penalty key (fun j => ‖P j x‖^2) c d -
      r * penalty key (fun j => ‖P j x‖^2) d c ≤
    if key c = key d then 0 else ‖P d (P c x)‖^2 := by
  by_cases e : key c = key d
  · simp only [penalty,ite_eq_left e,ite_eq_left e.symm]
    have h := sq_nonneg ‖P d x - P c x‖
    rw [norm_sub_sq_real] at h
    linarith only [mul_nonneg hr h,mul_nonneg (sq_nonneg r) (sq_nonneg ‖P d x‖)]
  · simp only [penalty,ite_eq_right e,ite_eq_right (Ne.symm e),mul_zero,sub_zero]
    have h := sq_nonneg ‖r • P d x - P d (P c x)‖
    rw [norm_sub_sq_real,real_inner_smul_left,← component P ortho d,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    linarith only [h]

variable [Nonempty C]

private theorem cross (x : H) (t : ℝ) :
    2*t * avg (fun c => ‖P c x‖^2) - t^2 * ‖x‖^2 ≤
      both (fun c d => inner ℝ (P d x) (P c x)) := by
  let g := fun c => P c x - t • x
  have h : 0 ≤ both fun c d => inner ℝ (g d) (g c) := by
    simp only [both,avg,← Finset.sum_div,← sum_inner,← inner_sum,real_inner_self_eq_norm_sq]
    positivity
  have self (j : C) : inner ℝ (P j x) x = ‖P j x‖^2 :=
    (component P ortho j x x).trans (real_inner_self_eq_norm_sq _)
  have flip (j : C) : inner ℝ x (P j x) = ‖P j x‖^2 :=
    (real_inner_comm _ _).trans (self j)
  simp only [g,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    self,flip,real_inner_self_eq_norm_sq] at h
  rw [sub,sub,sub,mul,mul,right (fun d => ‖P d x‖^2),left,left (C := C),avg_const,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  linarith only [h]

include rare in
theorem lower (x : H) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (4*r*t - r^2 - 2*r*δ) * avg (fun j => ‖P j x‖^2) - 2*r*t^2 * ‖x‖^2 ≤
      coherent key P x := by
  have h := mono (step key P ortho x hr)
  let u := fun c => ‖P c x‖^2
  rw [sub,sub,sub,mul,mul,mul,mul,swap (penalty key u),right] at h
  have pc := penalty_bound key rare u fun _ => sq_nonneg _
  unfold u at *
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left pc hr,
    mul_le_mul_of_nonneg_left (cross P ortho x t) hr]) h

include rare in
theorem cube (x : H) (norm : ‖x‖^2 = 1) :
    let p := avg fun j => ‖P j x‖^2
    δ ≤ p → p * (p - δ)^2 ≤ coherent key P x := by
  intro p ge
  have h := lower key rare P ortho x (sub_nonneg.mpr ge) p
  rw [norm] at h
  dsimp [p] at *
  linarith only [h]

end Cryptix.CertiAkita.Quantum.DistinctProbe
