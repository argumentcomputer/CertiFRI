import CryptixProofs.CertiAkita.DistinctReadout

/-!
# Comparing a checked answer to the heaviest recorded outcome

The modal answer is used only in the inequality. Neither experiment
computes it. The loss from selecting that one component is bounded
by the probability that two independent trials at the same challenge
give different accepted answers. The next step must account for the
cost of producing the same measured prefix twice.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.DistinctProbe

open Cryptix.CertiFRI.Oracle.Program
open scoped Classical

variable {R : Type} [Fintype R] [Nonempty R]

def top (u : R → ℝ) : R := Classical.choose (Finset.exists_max_image
  Finset.univ u Finset.univ_nonempty)

theorem top_ge (u : R → ℝ) (a : R) : u a ≤ u (top u) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ u
    Finset.univ_nonempty)).2 a (Finset.mem_univ a)

def conflict (u : R → ℝ) :=
  ∑ a, ∑ b, if a = b then 0 else u a * u b

omit [Nonempty R] in
theorem line (u : R → ℝ) (a : R) :
    (∑ b, if a = b then 0 else u a * u b) = u a * ((∑ b, u b) - u a) := by
  have h (b : R) : (if a = b then 0 else u a * u b) =
      u a * (u b - if a = b then u a else 0) := by
    split
    · subst b; simp
    · simp
  simp only [h,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem conflict_sq (u : R → ℝ) (pos : ∀ a, 0 ≤ u a) :
    ((∑ a, u a) - u (top u))^2 ≤ conflict u := by
  let t := ∑ a, u a
  have ge : u (top u) ≤ t := Finset.single_le_sum (f := u)
    (fun j _ => pos j) (Finset.mem_univ _)
  rw [sq]
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_self t (pos (top u)))
    (sub_nonneg.mpr ge)) ?_
  unfold t conflict
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [line]
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (top_ge u a)) (pos a)

variable {C B S : Type} [Fintype C] [Nonempty C] [Fintype S]
  (U : Strategy S C B) (V : C → B → Prop) (out : B → R) (ψ : State S)

def law (c : C) (a : R) := ‖select U V (fun _ => out) c a ψ‖^2

def mode (c : C) := top (law U V out ψ c)

def clipped (c : C) (b : B) := V c b ∧ out b = mode U V out ψ c

def peak := avg fun c => ‖U.accept (clipped U V out ψ) c ψ‖^2

def different := avg fun c => conflict (law U V out ψ c)

omit [Fintype C] [Nonempty C] in
theorem peak_eq (c : C) :
    ‖U.accept (clipped U V out ψ) c ψ‖^2 = law U V out ψ c (mode U V out ψ c) := by
  unfold law select
  suffices U.accept (clipped U V out ψ) c ψ =
      U.accept (fun e b => V e b ∧ out b = mode U V out ψ c) c ψ by rw [this]
  apply (U.act c).injective
  simp only [clipped,Strategy.accept,LinearIsometryEquiv.apply_symm_apply]

omit [Nonempty C] in
theorem projected (r : ℝ) :
    2*r * avg (fun c => ‖U.accept V c ψ‖^2) ≤
      2*r * peak U V out ψ + different U V out ψ + avg (fun _ : C => r^2) := by
  have h (c : C) : 2*r * ‖U.accept V c ψ‖^2 ≤
      2*r * ‖U.accept (clipped U V out ψ) c ψ‖^2 + conflict (law U V out ψ c) + r^2 := by
    rw [peak_eq,← select_sq U V (fun _ => out) c]
    let u := law U V out ψ c
    change 2*r * (∑ a, u a) ≤ 2*r * u (top u) + conflict u + r^2
    have e := conflict_sq u (fun _ => sq_nonneg _)
    linarith only [e,sq_nonneg ((∑ a, u a) - u (top u) - r)]
  have a := avg_mono h
  have scale (t : ℝ) (f : C → ℝ) : avg (fun c => t * f c) = t * avg f := by
    rw [avg,avg,← Finset.mul_sum,mul_div_assoc]
  rw [avg_add,avg_add,scale,scale] at a
  exact a

theorem loss_sq :
    (avg (fun c => ‖U.accept V c ψ‖^2) - peak U V out ψ)^2 ≤ different U V out ψ := by
  have h := projected U V out ψ
    (avg (fun c => ‖U.accept V c ψ‖^2) - peak U V out ψ)
  rw [avg_const] at h
  linarith only [h]

end Cryptix.CertiAkita.Quantum.DistinctProbe
