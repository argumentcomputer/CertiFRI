import CryptixProofs.CertiAkita.V7PhysicalThreshold
import CryptixProofs.CertiAkita.V7PinLedger

/-!
# Pinning and lookup tests on one committed-row function

The two later tests only matter after a successful pin. Reading
the preamble via the actual stored labels fixes the applicable
Johnson balls and bounds. Every predicate is charged before the
target counter stream is supplied.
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
open PrefixChain (Context Ready)

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
  (outside : Table) (policy : Interpret)
  {W : Type} (attempt : W → Option Sponge.Attempt)

def pin (tree : Tree) (pre : Pre) :=
  PinFailBatch starkModel (Profile.capped sys) (policy tree pre) (Profile.schedule sys).physicalTheta pre

def second (tree : Tree) (c : Context) (y : Fp5Model) :=
  Valid sys b c.1 ∧ ¬ pin sys policy tree c.1 c.2.2 ∧
    PinBetaFail starkModel (Profile.capped sys) (policy tree c.1) (Profile.schedule sys).physicalTheta c.1
      c.2.2 (batchPinVals starkModel c.2.1) y

def third (tree : Tree) (v : Context × Fp5Model) (y : Fp5Model) :=
  let c := v.1
  Valid sys b c.1 ∧ ¬ pin sys policy tree c.1 c.2.2 ∧
    PinGammaFail starkModel (Profile.capped sys) (policy tree c.1) (Profile.schedule sys).physicalTheta c.1
      c.2.2 (batchPinVals starkModel c.2.1) v.2 y

theorem first_rate (ready : Profile.prepared sys b = true) (T : Tree) (pre : Pre)
    (valid : Valid sys b pre) : FractionLE (pin sys policy T pre) (PinPrice.zRate b) := by
  let s := Profile.schedule sys
  have ad := ((Profile.prepared_iff ..).mp ready).1
  have lb : (Profile.capped sys).fri.logBlowup = s.lb := ad.1
  have gap : (1/2:ℝ)^(Profile.capped sys).fri.logBlowup < s.physicalTheta^2 := by rw [lb];exact s.physical_gap
  have length : (s.physicalTheta - (1/2:ℝ)^(Profile.capped sys).fri.logBlowup) /
      (s.physicalTheta^2 - (1/2:ℝ)^(Profile.capped sys).fri.logBlowup) < ((10:ℕ):ℝ) + 1 := by
    rw [lb]
    exact s.physical_list
  exact fractionLE_pinFailBatch (M := starkModel) (policy T pre) valid.rows
    s.physical_range.1 s.physical_range.2 gap length (valid.heights ready)

theorem second_rate (T : Tree) (c : Context) :
    FractionLE (second sys b policy T c) (PinPrice.betaRate b) := by
  by_cases h : Valid sys b c.1 ∧ ¬pin sys policy T c.1 c.2.2
  · exact (DrawPins.beta_rate h.1 h.2 c.2.1).mono_left (fun _ hit => hit.2.2)
  · exact (FractionLE.false.mono_right (PinPrice.beta_nonneg b)).mono_left
      (fun _ hit => h ⟨hit.1,hit.2.1⟩)

theorem third_rate (T : Tree) (v : Context × Fp5Model) :
    FractionLE (third sys b policy T v) (PinPrice.gammaRate sys b) := by
  by_cases h : Valid sys b v.1.1 ∧ ¬pin sys policy T v.1.1 v.1.2.2
  · exact (DrawPins.gamma_rate h.1 h.2 v.1.2.1 v.2).mono_left (fun _ hit => hit.2.2)
  · exact (FractionLE.false.mono_right (PinPrice.gamma_nonneg sys b)).mono_left
      (fun _ hit => h ⟨hit.1,hit.2.1⟩)

def zMiss := PinDraw.incident sys extra b vk outside
  (fun G => pin sys policy (frozen sys extra outside (PinDraw.embed sys extra) G)) attempt

def betaMiss := PrefixChain.incident₂ sys extra b vk outside attempt
  (fun G => second sys b policy (frozen sys extra outside (PrefixChain.embed sys extra 2) G))

def gammaMiss := PrefixChain.incident₃ sys extra b vk outside attempt
  (fun G => third sys b policy (frozen sys extra outside (PrefixChain.embed sys extra 3) G))

end Cryptix.CertiAkita.V7.PrefixPrice
