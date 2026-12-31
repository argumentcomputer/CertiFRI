import CryptixProofs.CertiAkita.BlindedHopHvzk
import CryptixProofs.CertiAkita.BlindedObserverView

/-!
# M22 algebraic challenge privacy against a quantum observer

The oracle is independent of the entire classical experiment. The
same classical record controls the observer and its auxiliary state
in both worlds. This theorem concerns the algebraic experiment with
independent public coins. A Fiat–Shamir transcript, a weighted mask
opening and a joint salt-hiding experiment require separate proofs.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Observer

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
open scoped Classical

open Cryptix.CertiFRI.P3

abbrev Public (k : ℕ) (R : Type*) := Fp5Model × Fp5Model × View k R

variable {k : ℕ} {R U : Type*} [Fintype R] [Fintype U] [Nonempty U]
  {point targets : Array GoldilocksExt5} {f : Columns} {xs : Fin k → GoldilocksField}
  (h : honest point targets f) (hk : k ≤ sampleCap) (inj : Function.Injective xs)
  (nz : ∀ i, xs i ≠ 0) (rest : Downstream R)

variable {B X W Y : Type*} [Fintype B] [Fintype X] [Fintype W] [Fintype Y]
  [Nonempty Y] (circuit : B → Strategy X W Y) (start other : B → Aux X W) (queries : B → ℕ)

include h hk inj nz

/-- The public record and auxiliary state can control an arbitrary
finite number of oracle calls. The common output map can report all
failure and retry information as well as the payload. -/
theorem wrapped_advantage (wrap : Public k R → U → B) :
    |observe circuit start queries
        (wrapped wrap (tagged fun γ => tagged (real point f xs rest γ))) -
      observe circuit start queries
        (wrapped wrap (tagged fun γ => tagged (sim point targets xs rest γ)))| ≤
      1 / (2 : ℝ)^319 :=
  (contraction circuit start queries _ _).trans (wrapped_uniform h hk inj nz rest wrap)

/-- If the conditional states differ, charge their average distance
under the simulated classical record. -/
theorem wrapped_auxiliary (wrap : Public k R → U → B) :
    let out := wrapped wrap (tagged fun γ => tagged (sim point targets xs rest γ))
    |observe circuit start queries
        (wrapped wrap (tagged fun γ => tagged (real point f xs rest γ))) -
      observe circuit other queries out| ≤ 1 / (2 : ℝ)^319 + loss start other out :=
  (with_loss circuit start other queries _ _).trans
    (add_le_add_left (wrapped_uniform h hk inj nz rest wrap) _)

variable {Payload Metadata U' : Type*} [Fintype Payload] [Fintype Metadata]
  [Fintype U'] {retryLimit : ℕ}

/-- Separate programs for emitting a report are sufficient if their
joint laws for output, abort, metadata and retry count agree at each
public input. The conditional quantum preparation is shared. -/
theorem reported_advantage
    (observer : Report Payload Metadata retryLimit → Strategy X W Y)
    (aux : Report Payload Metadata retryLimit → Aux X W)
    (q : Report Payload Metadata retryLimit → ℕ)
    {wrap : Public k R → U → Report Payload Metadata retryLimit}
    {wrap' : Public k R → U' → Report Payload Metadata retryLimit}
    (joint : SameLaw wrap wrap') :
    |observe observer aux q
        (wrapped wrap (tagged fun γ => tagged (real point f xs rest γ))) -
      observe observer aux q
        (wrapped wrap' (tagged fun γ => tagged (sim point targets xs rest γ)))| ≤
      1 / (2 : ℝ)^319 := by
  rw [← same_input observer aux q joint]
  exact wrapped_advantage h hk inj nz rest observer aux q wrap

end Cryptix.CertiAkita.BlindedHop.Observer
