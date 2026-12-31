import CryptixProofs.CertiAkita.PairedClaim
import CryptixProofs.CertiAkita.WeightedContinuation

/-!
# Sum of the checked paired and weighted component probabilities

These are distinct security experiments with a common query ceiling.
This theorem does not assume they are independent, supply an outer
extractor, or transfer the two events to an Ix forgery. The latter
requires a reduction to these precise events at the stated costs.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom
open OuterAir.Paired.Pinned
open scoped Classical

variable {W : Type*} (scope : Scope) (input : Adv W → Input) [Fintype W]
  {advU : ℕ → QState (Adv W) → QState (Adv W)} (hAdvU : ∀ k, IsUnitary (advU k))
  {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀) (Q Nv : ℕ)
  {T : Type} [Fintype T] (packet : T → ByteArray)
  (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 T) (q : ℕ)

def cap (N : ℕ) := ((N:ℝ)/2^128)^2

theorem combined_cost {N : ℕ} (air : q+101 ≤ N) (hop : Q+Nv ≤ N) :
    21/256 * target q + (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 +
      35/256 * cap N ≤ cap N := by
  have a : 21/256 * target q ≤ 21/256 * cap N := by
    unfold target cap
    gcongr
  have h : (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 ≤ 50/64 * cap N := by
    unfold cap
    gcongr
  exact (add_le_add (add_le_add a h) le_rfl).trans (le_of_eq (by ring))

/-- The 35/256 budget on the left is available only after paying for
all three named residuals and any further application reduction losses. -/
theorem paired_and_weighted {s : OuterAir.FirstFold.Setup}
    (pin : OuterAir.Example.pin? = some s)
    (hNv : whirVerifierQueryBound ≤ Nv) {N : ℕ}
    (air : q+101 ≤ N) (hop : Q+Nv ≤ N) (limit : N ≤ 2^64) :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    Qrom.probability A Qrom.xor q (bad packet s) +
      measProb (Forgery input Nv) run + 35/256 * cap N ≤
      Qrom.probability A Qrom.xor q (binding packet s) +
        measProb (Residual input Nv) run + measProb (ScopeError scope input Nv) run +
        cap N ∧ cap N ≤ 1/2^128 := by
  intro run
  constructor
  · have first := standard_reduction packet A q pin
    have second := forgery_bound scope input hAdvU hψ Q Nv hNv
      (hop.trans (limit.trans (by decide)))
    have costs := combined_cost Q Nv q air hop
    refine (add_le_add (add_le_add first second) le_rfl).trans ?_
    generalize Qrom.probability A Qrom.xor q (binding packet s) = b
    change b + _ + (measProb (Residual input Nv) run + measProb (ScopeError scope input Nv) run + _) +
      _ ≤ b + _ + _ + _
    generalize measProb (Residual input Nv) run = r
    generalize measProb (ScopeError scope input Nv) run = t
    linarith
  · have le : (N:ℝ) ≤ 2^64 := by exact_mod_cast limit
    unfold cap
    calc
      _ ≤ ((2:ℝ)^64 / 2^128)^2 := by gcongr
      _ = _ := by norm_num

end Cryptix.CertiAkita.BlindedHop.Weighted
