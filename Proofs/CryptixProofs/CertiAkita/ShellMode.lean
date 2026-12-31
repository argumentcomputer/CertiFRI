import CryptixProofs.CertiAkita.DistinctMode
import CryptixProofs.CertiAkita.ShellReadout

/-!
# A second bound for the readout of an unknown shell response

We compare to the largest checked component only inside the proof.
The right side uses the ordinary recorded-pair experiment plus a
conditional conflict probability. Weighting the latter for two
independent preparations requires a second copy of the Born weight.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellTicket

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle.Program
open Fp128.UnitShell Quantum.DistinctProbe
open scoped Classical

variable {B W : Type} [Fintype W] (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → Oracle p → Prop) (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ)
  {R : Lane p → Type} [∀ x, Fintype (R x)] (out : ∀ x, B → R x)

def opposing : Statistic p B W := fun H x U ψ =>
  different U (pass p choose P H x) (out x) ψ

variable [∀ x, Nonempty (R x)]

def largest : Statistic p B W := fun H x U ψ =>
  peak U (pass p choose P H x) (out x) ψ

theorem loss_reserve :
    let total := mean p packet choose A Q (shot p choose P)
    let high := mean p packet choose A Q (largest p choose P out)
    (total - high)^2 ≤ mean p packet choose A Q (opposing p choose P out) := by
  intro total high
  let r := total - high
  have h := mean_mono p packet choose A Q
    (fun H x U ψ => 2*r * shot p choose P H x U ψ)
    (fun H x U ψ => 2*r * largest p choose P out H x U ψ +
      opposing p choose P out H x U ψ + r^2)
    (fun H x U ψ _ => by
      have u := projected U (pass p choose P H x) (out x) ψ r
      rw [avg_const] at u
      exact u)
  rw [mean_scale,mean_add,mean_add,mean_scale,mean_const] at h
  change 2*r*total ≤ 2*r*high + _ + _ at h
  unfold r at h
  linarith only [h]

theorem largest_lower {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (4*r*t - r^2 - 2*r*rate) * mean p packet choose A Q (largest p choose P out) -
      2*r*t^2 ≤ mean p packet choose A Q (answers p choose P out) := by
  let a := 4*r*t - r^2 - 2*r*rate
  have h := mean_mono p packet choose A Q
    (fun H x U ψ => a * largest p choose P out H x U ψ + -(2*r*t^2))
    (answers p choose P out) (by
      intro H x U ψ unit
      let V := pass p choose P H x
      let u := slot (atSite p x.1)
      let high := Quantum.DistinctProbe.clipped U V (out x) ψ
      have k := Quantum.DistinctProbe.lower u (by
        intro c
        convert rare (atSite p x.1) c using 2
        funext d
        split <;> rfl) (U.accept high) (U.accept_orthogonal high) ψ hr t (δ := rate)
      rw [unit,mul_one] at k
      exact k.trans (comparison_le U V (fun _ => out x) u (mode U V (out x) ψ) ψ))
  rw [mean_add,mean_scale,mean_const] at h
  exact h

private theorem high_le {t u e g : ℝ} (step : ∀ r, 0 ≤ r →
    (4*r*t - r^2 - 2*r*u) * t - 2*r*t^2 ≤ e)
    (pos : 0 ≤ u) (ng : 0 ≤ g) (cap : e ≤ g^3) : t ≤ u + g := by
  by_cases h : u ≤ t
  · have a : t * (t-u)^2 ≤ e := by linarith only [step _ (sub_nonneg.mpr h)]
    have b : (t-u)^3 ≤ g^3 := by
      rw [show (t-u)^3 = (t-u) * (t-u)^2 by ring]
      exact (mul_le_mul_of_nonneg_right (sub_le_self t pos) (sq_nonneg _)).trans (a.trans cap)
    linarith only [(Odd.strictMono_pow (show Odd 3 by decide)).le_iff_le.mp b]
  · exact (le_of_not_ge h).trans (le_add_of_nonneg_right ng)

theorem mode_bound {η g : ℝ} (nη : 0 ≤ η) (ng : 0 ≤ g)
    (collide : mean p packet choose A Q (opposing p choose P out) ≤ η^2)
    (success : mean p packet choose A Q (answers p choose P out) ≤ g^3) :
    Qrom.probability A Qrom.xor Q (event p packet P) ≤ factor Q * (rate + g + η) := by
  have h := (loss_reserve p packet choose P A Q out).trans collide
  have low : |mean p packet choose A Q (shot p choose P) -
      mean p packet choose A Q (largest p choose P out)| ≤ η :=
    (sq_le_sq₀ (abs_nonneg _) nη).mp (by rw [sq_abs]; exact h)
  have high := high_le (t := mean p packet choose A Q (largest p choose P out))
    (u := rate) (fun _ hr => largest_lower p packet choose P A Q out hr _)
    (by unfold rate; positivity) ng success
  refine (one_shot p packet choose P A Q).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans low)).trans (add_le_add high le_rfl)

end Cryptix.CertiAkita.Shallow.ShellTicket
