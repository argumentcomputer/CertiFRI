import CryptixProofs.CertiAkita.PairedBudget
import CryptixProofs.CertiAkita.WeightedCompleteBound

/-!
# Paired consistency and full weighted opening accounting

The two probabilities are in their respective experiments. Adding their
bounds uses no independence. An application must still reduce its own
failure event to these events and pay for matrix binding, any mismatch
of the assigned public parameters and any additional reduction losses.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Complete

open Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom OuterAir.Paired.Pinned
open scoped Classical

variable {W : Type*} (scope : Scope) (input : Adv W → Input) [Fintype W]
  {advU : ℕ → QState (Adv W) → QState (Adv W)} (hAdvU : ∀ k, IsUnitary (advU k))
  {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀) (Q Nv : ℕ)
  {T : Type} [Fintype T] (packet : T → ByteArray)
  (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 T) (q : ℕ)
  {s : OuterAir.FirstFold.Setup} (pin : OuterAir.Example.pin? = some s)
  (hNv : whirVerifierQueryBound ≤ Nv) {N : ℕ}
  (air : q+101 ≤ N) (hop : Q+Nv ≤ N) (limit : N ≤ 2^64)

theorem at_most_128 {N : ℕ} (h : N ≤ 2^64) : cap N ≤ 1/2^128 := by
  have le : (N:ℝ) ≤ 2^64 := by exact_mod_cast h
  unfold cap
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 := by gcongr
    _ = _ := by norm_num

include pin hNv air hop limit

theorem paired_and_weighted :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    Qrom.probability A Qrom.xor q (bad packet s) +
      measProb (Forgery input Nv) run + 35/256 * cap N ≤
      Qrom.probability A Qrom.xor q (binding packet s) +
        measProb (ScopeError scope input Nv) run + cap N := by
  intro run
  have first := standard_reduction packet A q pin
  have second := adaptive_bound scope input hAdvU hψ Q Nv hNv
    (hop.trans (limit.trans (by decide)))
  refine (add_le_add (add_le_add first second) le_rfl).trans ?_
  rw [add_add_add_comm,add_assoc]
  exact add_le_add le_rfl (combined_cost Q Nv q air hop)

theorem paired_fixed (p : Parameters)
    (fixed : ∀ a, p = ⟨(input a).point,(input a).targets,(input a).em.msbWeights⟩) :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    Qrom.probability A Qrom.xor q (bad packet s) +
      measProb (Forgery input Nv) run + 35/256 * cap N ≤
      Qrom.probability A Qrom.xor q (binding packet s) + cap N := by
  intro run
  have first := standard_reduction packet A q pin
  have second := fixed_bound input hAdvU hψ Q Nv p fixed hNv
    (hop.trans (limit.trans (by decide)))
  refine (add_le_add (add_le_add first second) le_rfl).trans ?_
  rw [add_assoc,add_assoc,← add_assoc (21/256 * target q)]
  exact add_le_add le_rfl (combined_cost Q Nv q air hop)

/-- Explicit residual budget for the sum of the two component events.
The premise includes matrix binding and scope mismatch. -/
theorem paired_conditional
    (budget : Qrom.probability A Qrom.xor q (binding packet s) +
        measProb (ScopeError scope input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      35/256 * cap N) :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    Qrom.probability A Qrom.xor q (bad packet s) + measProb (Forgery input Nv) run ≤
      cap N ∧ cap N ≤ 1/2^128 := by
  intro run
  have h := paired_and_weighted scope input hAdvU hψ Q Nv packet A q pin hNv air hop limit
  exact ⟨le_of_add_le_add_right (h.trans ((add_le_add budget le_rfl).trans
    (le_of_eq (add_comm ..)))), at_most_128 limit⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.Complete
