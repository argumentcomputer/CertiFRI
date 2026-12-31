import CryptixProofs.CertiAkita.ShellJointMeasure

/-!
# Conflict and response bounds at one fixed original oracle

Keep only the specified address, with its actual Born weight. A pair
of independently prepared equal-challenge trials pays the square of
the loss from retaining the largest component. A single preparation
with two distinct challenges pays the cubic recovery term. The top
component is used only in the inequality.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellJoint.Fixed

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle.Program
open Fp128.UnitShell (slot)
open Quantum.DistinctProbe
open ShellTicket ShellCost
open Qrom.Reprogram (Slot)
open scoped Classical

variable {p : Plan} {B W : Type} [Fintype W]
  (packet : W → B) (choose : B → Lane p) (test : B → ScalarProgram p Bool)
  {R : Lane p → Type} [∀ x, Fintype (R x)] (out : ∀ x, B → R x)
  (A : Qrom.Prover (Lane p) Digest64 W) (Q Nv : ℕ)
  (H : ShellTicket.Table p) (x : Lane p)

def measured (f : Statistic p B W) :=
  avg fun j : Slot Q =>
    ShellTicket.weight p packet choose A Q H j x *
      f H x (continuation p packet A Q H j x) (start p packet choose A Q H j x)

def losses :=
  avg fun j : Slot Q => repeated packet choose test out A Q Nv H j x

theorem wt_le (j : Slot Q) : ShellTicket.weight p packet choose A Q H j x ≤ 1 :=
  (Finset.single_le_sum (f := ShellTicket.weight p packet choose A Q H j)
    (fun _ _ => weight_nonneg ..) (Finset.mem_univ x)).trans_eq (weight_total ..)

theorem recorded_bounds :
    let t := measured packet choose A Q H x (answers p choose (predicate test) out)
    0 ≤ t ∧ t ≤ 1 := by
  have both (j : Slot Q) :=
    record_le (continuation p packet A Q H j x) (pass p choose (predicate test) H x)
      (fun _ => out x) (slot (atSite p x.1)) (start p packet choose A Q H j x)
  constructor
  · exact avg_zero.symm.le.trans (avg_mono fun j =>
      mul_nonneg (weight_nonneg ..) (both j).1)
  · refine (avg_mono (fun j => ?_)).trans (avg_const 1).le
    exact (mul_le_of_le_one_left (both j).1 (wt_le packet choose A Q H x j)).trans
      ((both j).2.trans_eq (start_unit ..))

private theorem square_avg {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (avg f)^2 ≤ avg fun j => (f j)^2 := by
  have h := avg_mono (fun j => sq_nonneg (f j - avg f))
  let a := avg f
  have line (j : I) : (f j - a)^2 = (f j)^2 + ((-2*a) * f j + a^2) := by ring
  have hn : 0 ≤ avg fun j => (f j - a)^2 := avg_zero.symm.le.trans h
  simp only [line,avg_add,avg_scale,avg_const] at hn
  unfold a at hn
  linarith only [hn]

variable [∀ x, Nonempty (R x)]

theorem loss_sq_bound (budget : ∀ b, (test b).QueryBound Nv) :
    (measured packet choose A Q H x (shot p choose (predicate test)) -
     measured packet choose A Q H x (largest p choose (predicate test) out))^2 ≤
    losses packet choose test out A Q Nv H x := by
  have sub {I : Type} [Fintype I] (f g : I → ℝ) :
      avg f - avg g = avg (fun i => f i - g i) := by
    rw [avg,avg,avg,←sub_div,Finset.sum_sub_distrib]
  rw [measured,measured,sub]
  refine (square_avg _).trans (avg_mono fun j => ?_)
  rw [←mul_sub,mul_pow,repeated_eq packet choose test out A Q Nv H j x budget]
  exact mul_le_mul_of_nonneg_left (loss_sq _ _ _ _) (sq_nonneg _)

theorem majorize {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (4*r*t - r^2 - 2*r*rate) *
      measured packet choose A Q H x (largest p choose (predicate test) out) - 2*r*t^2 ≤
      measured packet choose A Q H x (answers p choose (predicate test) out) := by
  let a := 4*r*t - r^2 - 2*r*rate
  let c := 2*r*t^2
  have nn : 0 ≤ c := by unfold c; positivity
  rw [sub_eq_add_neg,measured,measured,←avg_scale,←avg_const (R := Slot Q) (-c),← avg_add]
  refine avg_mono fun j => ?_
  let U := continuation p packet A Q H j x
  let ψ := start p packet choose A Q H j x
  let V := pass p choose (predicate test) H x
  let w := ShellTicket.weight p packet choose A Q H j x
  let key := slot (atSite p x.1)
  let clippedV := Quantum.DistinctProbe.clipped U V (out x) ψ
  have point := Quantum.DistinctProbe.lower key (by
    intro d
    convert rare (atSite p x.1) d using 2
    funext e
    split <;> rfl) (U.accept clippedV) (U.accept_orthogonal clippedV) ψ hr t (δ := rate)
  rw [show ‖ψ‖^2 = 1 from start_unit ..,mul_one] at point
  have reserve := point.trans (comparison_le U V (fun _ => out x) key (mode U V (out x) ψ) ψ)
  have scaled := mul_le_mul_of_nonneg_left reserve (weight_nonneg p packet choose A Q H j x)
  change w * (a * peak U V (out x) ψ - c) ≤ w * recorded U V (fun _ => out x) key ψ at scaled
  change a * (w * peak U V (out x) ψ) + -c ≤ w * recorded U V (fun _ => out x) key ψ
  have saving : w*c ≤ c := mul_le_of_le_one_left nn (wt_le packet choose A Q H x j)
  linarith only [scaled,saving]

theorem small (budget : ∀ b, (test b).QueryBound Nv) {η g : ℝ}
    (nη : 0 ≤ η) (ng : 0 ≤ g) (paid : losses packet choose test out A Q Nv H x ≤ η^2)
    (low : measured packet choose A Q H x (answers p choose (predicate test) out) ≤ g^3) :
    measured packet choose A Q H x (shot p choose (predicate test)) ≤ rate + g + η := by
  let t := measured packet choose A Q H x (largest p choose (predicate test) out)
  have charge := (loss_sq_bound packet choose test out A Q Nv H x budget).trans paid
  have gap : |measured packet choose A Q H x (shot p choose (predicate test)) - t| ≤ η :=
    (sq_le_sq₀ (abs_nonneg _) nη).mp (by rw [sq_abs];exact charge)
  suffices peak_le : t ≤ rate + g from
    (sub_le_iff_le_add'.mp ((le_abs_self _).trans gap)).trans (add_le_add peak_le le_rfl)
  by_cases ge : rate ≤ t
  · have h := (majorize packet choose test out A Q H x (sub_nonneg.mpr ge) t).trans low
    have cube : (t-rate)^3 ≤ g^3 := by
      have square : t * (t-rate)^2 ≤ g^3 := by
        change (4*(t-rate)*t - (t-rate)^2 - 2*(t-rate)*rate)*t - 2*(t-rate)*t^2 ≤ g^3 at h
        linarith only [h]
      rw [show (t-rate)^3 = (t-rate) * (t-rate)^2 by ring]
      exact (mul_le_mul_of_nonneg_right
        (sub_le_self t (by unfold rate;positivity)) (sq_nonneg _)).trans square
    linarith only [(Odd.strictMono_pow (show Odd 3 by decide)).le_iff_le.mp cube]
  · exact (le_of_not_ge ge).trans (le_add_of_nonneg_right ng)

end Cryptix.CertiAkita.Shallow.ShellJoint.Fixed
