import CryptixProofs.CertiAkita.ReprogramMean

/-!
# Powers of the selected-ticket expectation

Repeated use of the tangent inequality for the cube transfers the
coherent eight-coordinate bound to the actual weighted mixture of
measured branches. The proof never replaces the mixture by an
unweighted average over addresses.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiBlake2b (Digest64)
open OuterGkr
open scoped Classical

variable {W : Type} [Fintype W]
  (context : Digest64 → Context) (frame : W → ByteArray)
  (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)
  (f : Statistic W) (positive : ∀ k U v, ‖v‖^2 = 1 → 0 ≤ f k U v)

include positive

theorem mean_nonneg : 0 ≤ mean context frame A Q f :=
  (mean_const context frame A Q 0).symm.le.trans
    (mean_mono context frame A Q _ _ positive)

omit positive in
private theorem tangent {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    3 * p^2 * t ≤ t^3 + 2*p^3 := by
  have h := mul_nonneg (sq_nonneg (t-p)) (add_nonneg ht (show 0 ≤ 2*p by positivity))
  linarith only [h]

theorem mean_cube :
    (mean context frame A Q f)^3 ≤ mean context frame A Q (fun k U v => (f k U v)^3) := by
  let p := mean context frame A Q f
  have hp : 0 ≤ p := mean_nonneg context frame A Q f positive
  have h := mean_mono context frame A Q
    (fun k U v => 3*p^2 * f k U v)
    (fun k U v => (f k U v)^3 + 2*p^3)
    (fun k U v unit => tangent hp (positive k U v unit))
  rw [mean_scale,mean_add,mean_const] at h
  change 3*p^2*p ≤ _ at h
  change p^3 ≤ _
  linarith only [h]

theorem mean_power (j : ℕ) :
    (mean context frame A Q f)^(3^j) ≤
      mean context frame A Q (fun k U v => (f k U v)^(3^j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [pow_succ (3:ℕ) j,pow_mul]
    refine ((Odd.strictMono_pow (show Odd 3 by decide)).monotone ih).trans ?_
    exact mean_cube context frame A Q (fun k U v => (f k U v)^(3^j))
      (fun k U v h => pow_nonneg (positive k U v h) _)

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
