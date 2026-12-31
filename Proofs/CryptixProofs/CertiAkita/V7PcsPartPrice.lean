import CryptixProofs.CertiAkita.V7PcsPart

/-!
# Physical opening probabilities for a single prover

The five scores use the very same isolated circuit and APQ2 table.
Their sum is the residual probability appearing after the five
extension draws. An external estimate may uniformly bound
the individual charges one at a time.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PcsPart

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open WireHash (Reply Right Table)
open PcsStep (Run Frame)
open DrawPins (Rows)
open PrefixPrice (physical rows Interpret)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open OuterAir.Paired.Public (Hash)

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
    (outside : Table) (policy : Interpret)
    {W : Type} (read : W → Option Sponge.Attempt)

variable [Fintype W] (Q : ℕ) (A : Qrom.Prover (WireHash.Domain sys extra) Reply W)
    (h : Hash)

def charge (c : Site) :=
  Qrom.probability (WireHash.pureInner sys extra Q A h) Qrom.xor Q
    (part sys extra b vk outside policy (read ∘ Qrom.Local.output) c)

def Limit (c : Site) (rate : ℝ) :=
  ∀ (U : Type) [Fintype U] (attempt : U → Option Sponge.Attempt)
    (M : Qrom.Prover (Right sys extra) Reply U),
    Qrom.probability M Qrom.xor Q (part sys extra b vk outside policy attempt c) ≤ rate

variable (fixed : FixedKey.check (Profile.capped sys) b = true) (one : b.shards = 1)
include fixed one

theorem score :
    WireHash.pcsScore sys b vk read extra outside Q A policy h =
      ∑ c, charge sys extra b vk outside policy read Q A h c :=
  price sys extra b vk outside policy (read ∘ Qrom.Local.output) fixed one
    (WireHash.pureInner sys extra Q A h) Q

theorem aggregate {r : ℝ} (rates : Site → ℝ) (room : ∑ c, rates c ≤ r)
    (each : ∀ c, Limit sys extra b vk outside policy Q c (rates c)) :
    PrefixPrice.PcsLimit sys extra b vk outside policy Q r := by
  intro U inst attempt M
  rw [price sys extra b vk outside policy attempt fixed one M Q]
  exact (Finset.sum_le_sum fun c _ => each c U attempt M).trans room

end Cryptix.CertiAkita.V7.PcsPart
