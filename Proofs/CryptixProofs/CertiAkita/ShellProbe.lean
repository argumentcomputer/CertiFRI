import CryptixProofs.CertiAkita.DistinctReadout
import CryptixProofs.CertiAkita.ShellTicket

/-!
# Distinct challenges at a measured shell lane

Use a single scale across all measured histories. Equal decoded slots
are excluded before squaring, even when the circuit uses the entire
digest. This retains a term linear in the slot probability after the
Fiat–Shamir loss.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellTicket

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle.Program
open Fp128.UnitShell Quantum.DistinctProbe
open scoped Classical

set_option exponentiation.threshold 512

def rate : ℝ := 1 / 2^265

def factor (Q : ℕ) := ((2*Q+1:ℕ):ℝ)^2

theorem rare (u : Profile) (c : Digest64) :
    avg (fun d => if slot u c = slot u d then (1 : ℝ) else 0) ≤ rate := by
  have h := (draw_rate u (draw u c)).mono_left (q := fun d => slot u c = slot u d)
    (fun d e => by rw [draw,draw,e])
  exact (div_le_iff₀ (by positivity : 0 < (Fintype.card Digest64:ℝ))).mpr h.sum_ite_le

variable {B W : Type} [Fintype W] (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → Oracle p → Prop) (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ)

def twice : Statistic p B W := fun H x U ψ =>
  coherent (slot (atSite p x.1)) (U.accept (pass p choose P H x)) ψ

theorem twice_nonneg (H : Table p) (x : Lane p)
    (U : Quantum.Strategy (Register p W) Digest64 B) (ψ : Quantum.State (Register p W)) :
    0 ≤ twice p choose P H x U ψ := by
  have hz : both (C := Digest64) (fun _ _ => 0) = 0 := by rw [left,avg_const]
  refine hz.symm.le.trans (mono fun _ _ => ?_)
  split
  · exact le_rfl
  · exact sq_nonneg _

variable (reward : Statistic p B W)
  (cover : ∀ H x U ψ, ‖ψ‖^2 = 1 → twice p choose P H x U ψ ≤ reward H x U ψ)
include cover

theorem supporting {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (4*r*t - r^2 - 2*r*rate) * mean p packet choose A Q (shot p choose P) -
      2*r*t^2 ≤ mean p packet choose A Q reward := by
  let a := 4*r*t - r^2 - 2*r*rate
  have h := mean_mono p packet choose A Q
    (fun H x U ψ => a * shot p choose P H x U ψ + -(2*r*t^2)) reward (by
      intro H x U ψ unit
      have k := Quantum.DistinctProbe.lower (slot (atSite p x.1)) (by
        intro c
        convert rare (atSite p x.1) c using 2
        funext d
        split <;> rfl) (U.accept (pass p choose P H x))
        (U.accept_orthogonal (pass p choose P H x)) ψ hr t (δ := rate)
      rw [unit,mul_one] at k
      exact k.trans (cover H x U ψ unit))
  rw [mean_add,mean_scale,mean_const] at h
  exact h

theorem shifted_cube :
    let t := mean p packet choose A Q (shot p choose P)
    rate ≤ t → t * (t - rate)^2 ≤ mean p packet choose A Q reward := by
  intro t ge
  have h := supporting p packet choose P A Q reward cover (sub_nonneg.mpr ge) t
  unfold t at *
  linarith only [h]

theorem transfer :
    let a := Qrom.probability A Qrom.xor Q (event p packet P)
    let cost := mean p packet choose A Q reward
    (max 0 (a - factor Q * rate))^3 ≤ (factor Q)^3 * cost := by
  intro a cost
  let t := mean p packet choose A Q (shot p choose P)
  have nn : 0 ≤ factor Q := sq_nonneg _
  have h : a ≤ factor Q * t := one_shot ..
  by_cases ge : rate ≤ t
  · have u : max 0 (a - factor Q * rate) ≤ factor Q * (t-rate) := by
      rw [mul_sub]
      exact max_le (sub_nonneg.mpr (mul_le_mul_of_nonneg_left ge nn)) (by gcongr)
    have v : (t-rate)^3 ≤ cost := by
      rw [show (t-rate)^3 = (t-rate) * (t-rate)^2 by ring]
      exact (mul_le_mul_of_nonneg_right (sub_le_self t (by unfold rate; positivity))
        (sq_nonneg _)).trans (shifted_cube p packet choose P A Q reward cover ge)
    refine (pow_le_pow_left₀ (le_max_left 0 _) u 3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left v (pow_nonneg nn _)
  · have small := h.trans (mul_le_mul_of_nonneg_left (le_of_not_ge ge) nn)
    rw [max_eq_left (sub_nonpos.mpr small),zero_pow (by decide : (3:ℕ) ≠ 0)]
    have hn : 0 ≤ cost :=
      (mean_const p packet choose A Q 0).symm.le.trans
        (mean_mono p packet choose A Q _ reward fun H x U ψ unit =>
          (twice_nonneg p choose P H x U ψ).trans (cover H x U ψ unit))
    exact mul_nonneg (pow_nonneg nn _) hn

omit cover in
theorem slot_budget :
    factor Q * rate ≤ 1/128 * (((Q+1:ℕ):ℝ) / 2^128)^2 := by
  have h : ((2*Q+1:ℕ):ℝ)^2 ≤ (2 * ((Q+1:ℕ):ℝ))^2 := by
    have e : 2*Q+1 ≤ 2*(Q+1) := by omega
    exact_mod_cast Nat.pow_le_pow_left e 2
  unfold factor rate
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 1/2^265)).trans_eq (by ring)

end Cryptix.CertiAkita.Shallow.ShellTicket
