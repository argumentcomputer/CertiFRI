import Cryptix.CertiAkita.Protocol

/-!
# Verifier challenges

Each operation sees only the transcript prefix preceding its draw. A
concrete instantiation binds the public parameters in the initial state.
The root uses one attempt, and the terminal resamples all coordinates
together for each nonce. The verifier rejects failed draws via `valid`.
-/

namespace Cryptix.CertiAkita

structure Oracle (q : Nat) (σ : Type) where
  /-- Bind the commitment, point, evaluation and D/H payload, then draw c. -/
  start : R q → Point q → Fin q → R q → (Nat → R q) × σ
  /-- Bind the terminal inner images before drawing α, τ₀ and τ₁. -/
  bindImages : σ → List (R q) → (Fin q × List (Fin q) × List (Fin q)) × σ
  range : σ → Sumcheck.RangeMsg q → Fin q × σ
  /-- Bind the Stage 1 result and draw ζbin followed by γ. -/
  combine : σ → Fin q → (Fin q × Fin q) × σ
  fused : σ → Sumcheck.FusedMsg q → Fin q × σ
  /-- Bind the witness claim, all terminal partials and the candidate nonce. -/
  finish : σ → Fin q → List (R q) → Nat → (Nat → R q)
  valid : σ → Bool
  tries : Nat

end Cryptix.CertiAkita
