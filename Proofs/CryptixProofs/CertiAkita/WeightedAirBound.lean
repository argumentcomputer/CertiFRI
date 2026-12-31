import CryptixProofs.CertiAkita.WeightedAdaptive
import CryptixProofs.CertiAkita.WeightedAirEvent
import CryptixProofs.CertiAkita.WeightedPaired

/-!
# Applying the weighted opening bound to AIR-derived requests

For a recorded WHIR request, quantify over both envelope verifiers and
all configurations that actually yield that request. The charged quantum
queries are those of the adversary and the weighted WHIR recorder. A
reduction producing such a request from an arbitrary outer proof must
still count the work and oracle calls of the outer verifier.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive

open Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom OuterAir.Paired.Pinned
open scoped Classical

variable {W : Type*} (policy : Policy) (input : Adv W → Input)

def EnvelopeFailure (Nv : ℕ) (st : Outcome W Nv) : Prop :=
  AirEvent.Bad st.2 (input (verSavedAdv st.1))

theorem failure_implies (Nv : ℕ) (st : Outcome W Nv) :
    EnvelopeFailure input Nv st → Forgery input Nv st := AirEvent.failed

variable [Fintype W] {advU : ℕ → QState (Adv W) → QState (Adv W)}
  (hAdvU : ∀ k, IsUnitary (advU k)) {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀)
  (Q Nv : ℕ)

theorem envelope_reduction (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    measProb (EnvelopeFailure input Nv) run ≤ measProb (Mismatch policy input Nv) run +
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  intro run
  exact (measProb_mono (failure_implies input Nv) run).trans
    (reduction policy input hAdvU hψ Q Nv hNv hN)

theorem envelope_at_64 (weights : ∀ a, Matches policy (input a))
    (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^64) :
    measProb (EnvelopeFailure input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) / 2^128 :=
  (measProb_mono (failure_implies input Nv) _).trans
    (opening_at_64 policy input hAdvU hψ Q Nv weights hNv hN)

variable {T : Type} [Fintype T] (packet : T → ByteArray)
  (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 T) (q : ℕ)
  {s : OuterAir.FirstFold.Setup} (pin : OuterAir.Example.pin? = some s)
  (hNv : whirVerifierQueryBound ≤ Nv) {N : ℕ}
  (air : q+101 ≤ N) (hop : Q+Nv ≤ N) (limit : N ≤ 2^64)

include pin hNv air hop limit

/-- Accounting for two separate experiments with a common ceiling. -/
theorem paired_reduction :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    Qrom.probability A Qrom.xor q (bad packet s) +
      measProb (Forgery input Nv) run + 35/256 * cap N ≤
      Qrom.probability A Qrom.xor q (binding packet s) +
        measProb (Mismatch policy input Nv) run + cap N := by
  intro run
  have first := standard_reduction packet A q pin
  have second := reduction policy input hAdvU hψ Q Nv hNv (hop.trans (limit.trans (by decide)))
  refine (add_le_add (add_le_add first second) le_rfl).trans ?_
  rw [add_add_add_comm,add_assoc]
  exact add_le_add le_rfl (combined_cost Q Nv q air hop)

theorem paired_conditional
    (budget : Qrom.probability A Qrom.xor q (binding packet s) +
        measProb (Mismatch policy input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      35/256 * cap N) :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    Qrom.probability A Qrom.xor q (bad packet s) + measProb (EnvelopeFailure input Nv) run ≤
      cap N ∧ cap N ≤ 1/2^128 := by
  intro run
  have h := paired_reduction policy input hAdvU hψ Q Nv packet A q pin hNv air hop limit
  have step := h.trans ((add_le_add budget le_rfl).trans (le_of_eq (add_comm ..)))
  exact ⟨(add_le_add le_rfl (measProb_mono (failure_implies input Nv) run)).trans
    (le_of_add_le_add_right step), Complete.at_most_128 limit⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive
