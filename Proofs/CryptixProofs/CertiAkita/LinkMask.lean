import CryptixProofs.CertiAkita.LinkMaskSelected
import CryptixProofs.CertiAkita.LinkMaskAverage
import CryptixProofs.CertiAkita.LinkMaskUnion

/-!
# Random terminal-row masking for adaptive chains

The color is averaged over the original measured experiment first.
For each fixed color, an injective address embedding routes nonred
terminal queries to an independent oracle. Conditioning on that oracle
leaves the full active query budget Q. There is no assumption on the
order of the original prover's queries.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Chain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical


variable {M W : Type} [Fintype M] [DecidableEq M] [Fintype W]

theorem mask_bound (k : ℕ) (A : Prover (Address M k) Digest64 W) (Q : ℕ)
    (P : W → Oracle M k → Prop) (good : Color → W → Oracle M k → Prop) (B : ℝ)
    (many : ∀ w T, P w T → Plenty (fun color => good color w T))
    (fixed : ∀ (color : Color) (G : Frozen k) (U : Type) [Fintype U]
      (C : Prover (Address M k) Digest64 U) (read : U → W),
      probability C xor Q (fun u H =>
        P (read u) (overlay color H G) ∧ good color (read u) (overlay color H G)) ≤ B) :
    probability A xor Q P ≤ 128 * B := by
  let event := fun (color : Color) w T => P w T ∧ good color w T
  apply probability_average A xor Q P event B
  · intro w T hit
    exact (many w T hit).mono fun _ ok => ⟨hit,ok⟩
  · intro color
    exact overlay_bound color A Q (event color) B (fixed color)

end Cryptix.CertiAkita.Qrom.Chain
