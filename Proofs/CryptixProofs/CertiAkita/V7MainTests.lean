import CryptixProofs.CertiAkita.V7MainBound
import CryptixProofs.CertiAkita.V7MainRateSampled
import CryptixProofs.CertiAkita.V7MainPriceLive

/-!
# Physical tests at the constraint and evaluation rounds

Both tests obtain the same committed rows from the Merkle component
and the decoded preamble. An invalid header in a recorded context is
never marked. Header validity for an actual acceptance follows from
the verified system, the size checks and the sampled proof.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PrefixPrice

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiWHIR.Hop3Air
open WireHash (Reply Right Table span)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash
open Cryptix.CertiAkita.Qrom
open PinDraw (World Pre Valid)
open Qrom.Chain (Address Row)
open Physical (Key)
open Cryptix.CertiFRI.Oracle (FractionLE)
open PrefixChain (Context Ready Loaded BeforeAlpha BeforeZeta)

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
  (outside : Table) (policy : Interpret)
  {W : Type} (attempt : W → Option Sponge.Attempt)

def fourth (tree : Tree) (c : BeforeAlpha) (x : Fp5Model) :=
  HeaderOk (Profile.capped sys) b.toBounds c.2.hdr ∧
    MainRate.alphaMiss (Profile.capped sys) (policy tree c.1) (Profile.schedule sys).physicalTheta c.2 x

def fifth (tree : Tree) (c : BeforeZeta) (x : Fp5Model) :=
  HeaderOk (Profile.capped sys) b.toBounds c.1.2.hdr ∧
    MainRate.zetaMiss (Profile.capped sys) (policy tree c.1.1) (Profile.schedule sys).physicalTheta
      c.1.2 c.2.1 c.2.2 x

def alphaMiss := PrefixChain.incident₄ sys extra b vk outside attempt
  (fun G => fourth sys b policy (frozen sys extra outside (PrefixChain.embed sys extra 4) G))

def zetaMiss := PrefixChain.incident₅ sys extra b vk outside attempt
  (fun G => fifth sys b policy (frozen sys extra outside (PrefixChain.embed sys extra 5) G))

variable (prepared : Profile.prepared sys b = true)
  (fixed : FixedKey.check (Profile.capped sys) b = true)
include prepared fixed

theorem fourth_rate (T : Tree) (c : BeforeAlpha) :
    FractionLE (fourth sys b policy T c) (MainPrice.alphaRate sys) := by
  by_cases h : HeaderOk (Profile.capped sys) b.toBounds c.2.hdr
  · exact (MainRate.alpha_rate (com := policy T c.1) (c := c.2) prepared fixed h).mono_left
      (fun _ hit => hit.2)
  · exact (FractionLE.false.mono_right (MainPrice.alpha_nonneg sys)).mono_left
      (fun _ hit => h hit.1)

theorem fifth_rate (T : Tree) (c : BeforeZeta) :
    FractionLE (fifth sys b policy T c) (MainPrice.zetaRate sys) := by
  by_cases h : HeaderOk (Profile.capped sys) b.toBounds c.1.2.hdr
  · exact (MainRate.zeta_rate (com := policy T c.1.1) (c := c.1.2) (q := c.2.1) (α := c.2.2)
      prepared fixed h).mono_left (fun _ hit => hit.2)
  · exact (FractionLE.false.mono_right (MainPrice.zeta_nonneg sys)).mono_left
      (fun _ hit => h hit.1)

theorem charge_main [Fintype W] (A : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ) :
    Qrom.probability A Qrom.xor Q (fun w T => alphaMiss sys extra b vk outside policy attempt w T ∨
      zetaMiss sys extra b vk outside policy attempt w T) ≤
      Chain.price Q 5 (MainPrice.alphaRate sys) + Chain.price Q 6 (MainPrice.zetaRate sys) := by
  apply le_trans (Qrom.probability_split A Qrom.xor Q _
    (alphaMiss sys extra b vk outside policy attempt) (zetaMiss sys extra b vk outside policy attempt)
    (fun _ _ h => h))
  exact add_le_add
    (PrefixChain.fourth_bound sys extra b vk outside attempt A Q fixed
      (MainPrice.alpha_nonneg sys)
      (fun G => fourth sys b policy (frozen sys extra outside (PrefixChain.embed sys extra 4) G))
      (fun _ => fourth_rate sys b policy prepared fixed _))
    (PrefixChain.fifth_bound sys extra b vk outside attempt A Q fixed
      (MainPrice.zeta_nonneg sys)
      (fun G => fifth sys b policy (frozen sys extra outside (PrefixChain.embed sys extra 5) G))
      (fun _ => fifth_rate sys b policy prepared fixed _))

end Cryptix.CertiAkita.V7.PrefixPrice
