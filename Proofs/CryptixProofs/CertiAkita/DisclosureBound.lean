import CryptixProofs.CertiAkita.AirStageBound

/-!
# Conditional end-to-end bound for the disclosed multiplication frame

The bad event includes failure of deterministic recovery of the expected
grid. Its computational part has four explicit evidence games on the
work register. A successful arithmetic or pin check supplies no advantage
bound for those games.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

namespace Disclosure

/-- Even a distinct, internally consistent set of native rows is charged
if the decoder recovers a different table from the one committed. -/
def Extracted (s : Setup) (ctx : Context) (g : Grid) (b : ByteArray) :=
  recover? b = some g ∧ Certified s ctx (commit s g) b

theorem recovered_or_miss (s : Setup) (ctx : Context) (g : Grid) (b : ByteArray)
    (H : Oracle 9) (ok : verifyWith H s ctx (commit s g) b = true)
    (bad : ¬Extracted s ctx g b) :
    OtherGrid s g b ∨ Miss 9 ctx (commit s g) (asTrace g) (prefixBytes b) H := by
  by_cases different : OtherGrid s g b
  · exact Or.inl different
  apply split s ctx g b H ok
  intro valid
  obtain ⟨size,_,t,_,_,read,_,eq,_⟩ := accepted ok
  have same : t = g := by
    by_contra ne
    exact different ⟨t,read,ne,eq⟩
  subst t
  exact bad ⟨(recover_iff ..).mpr ⟨size,(decode_iff ..).mp read⟩,valid⟩

variable {W : Type} [Fintype W] (s : Setup) (ctx : Context) (g : Grid)
  (input : W → ByteArray) (A : Qrom.Prover (Key 9) Digest64 W) (Q : ℕ)

def failure :=
  Qrom.probability A Qrom.xor Q (fun w H =>
    verifyWith H s ctx (commit s g) (input w) = true ∧ ¬Extracted s ctx g (input w))

/-- The only computational costs in this inequality are the probabilities
of the four disjoint accepted layer events. No security of the setup or
of an individual matrix is assumed in the reduction. -/
theorem layer_reduction :
    failure s ctx g input A Q ≤
      layers A Q s g input (fun w H => verifyWith H s ctx (commit s g) (input w) = true) +
      AirBudget.amount (AirBudget.disclosed.information Q) := by
  rw [← layer_partition]
  unfold failure
  have err := event_bound 9 ctx (commit s g) (asTrace g) (fun w => prefixBytes (input w))
    A Q (fun w H => Miss 9 ctx (commit s g) (asTrace g) (prefixBytes (input w)) H)
    (fun _ _ h => h)
  rw [AirBudget.information_eq]
  refine le_trans ?_ (add_le_add le_rfl err)
  · apply Qrom.probability_split
    rintro w H ⟨ok,bad⟩
    exact (recovered_or_miss s ctx g _ H ok bad).imp_left fun other => ⟨ok,other⟩

theorem certified_bound {l : Limits}
    (ok : l.fits Q = true) (paid : Within A Q s g input l) :
    failure s ctx g input A Q ≤ AirBudget.disclosed.curve Q ∧
      AirBudget.disclosed.curve Q ≤ 1 / 2^128 :=
  ⟨(layer_reduction s ctx g input A Q).trans
    ((add_le_add (bound_layers A Q s g input _ l paid) le_rfl).trans
      (AirBudget.disclosed.checked ok)), AirBudget.disclosed.useful ok⟩

end Disclosure

namespace Example

variable {W : Type} [Fintype W] (input : W → ByteArray)
  (A : Qrom.Prover (Key 9) Digest64 W) (Q : ℕ)

/-- Concrete byte verifier with the same pin and reference row generator.
The four per-stage bounds are separate premises on the measured output.
The probability is over fresh experiments, not a score on one frame. -/
theorem checked_recovery (l : Disclosure.Limits) (ok : budgetOK Q l = true)
    (paid : ∀ s, pin? = some s → Disclosure.Within A Q s (grid rows) input l) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      modeled H (input w) = true ∧
        ¬(Disclosure.recover? (input w) = some (grid rows) ∧ Correct (input w))) ≤
      (((Q+84 : ℕ) : ℝ) / 2^128)^2 ∧
    (((Q+84 : ℕ) : ℝ) / 2^128)^2 ≤ 1 / 2^128 := by
  obtain ⟨fits,s,hs,cm⟩ := (budgetOK_iff Q l).mp ok
  have per := paid s ((pin_iff s).mpr ⟨hs,cm⟩)
  obtain ⟨bound,useful⟩ := Disclosure.certified_bound s context (grid rows) input A Q fits per
  refine ⟨le_trans ?_ bound,useful⟩
  apply Disclosure.monotone
  rintro w H ⟨accept,failed⟩
  rw [modeled,hs] at accept
  rw [cm]
  split at accept
  · contradiction
  · refine ⟨accept,?_⟩
    rintro ⟨read,valid⟩
    exact failed ⟨read,s,hs,by rwa [cm] at valid⟩

end Example
end Cryptix.CertiAkita.OuterAir
