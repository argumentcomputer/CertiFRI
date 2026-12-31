import CryptixProofs.CertiAkita.V7PinTests
import CryptixProofs.CertiAkita.V7PinPriceLive
import CryptixProofs.CertiAkita.V7DrawPinsBalanceRounds

/-!
# The three shared challenges in the original physical experiment

An output may choose its own preamble and pin arrays. It must still
match the inputs used to obtain the successive digests. The three
probabilities are bounded on the original prover, with no conditioning
on acceptance and no independence required between the rounds.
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

def rows (a : Sponge.Attempt) (T : World sys extra) :=
  policy (tree sys extra outside T) a.batch.preamble

def safe (a : Sponge.Attempt) (T : World sys extra) :=
  DrawPins.ActualSafe (Profile.capped sys) vk a (physical sys extra outside T)
    (rows sys extra outside policy a T) (Profile.schedule sys).physicalTheta

def escapes (w : W) (T : World sys extra) :=
  ∃ a, attempt w = some a ∧ Ready sys extra b vk outside a T ∧
    ¬safe sys extra vk outside policy a T

attribute [local irreducible] WireHash.execute WireHash.feed PinFailBatch
  PinBetaFail PinGammaFail Physical.firstProgram

theorem cases (w : W) (T : World sys extra)
    (h : escapes sys extra b vk outside policy attempt w T) :
    (zMiss sys extra b vk outside policy attempt w T ∨
      betaMiss sys extra b vk outside policy attempt w T) ∨
      gammaMiss sys extra b vk outside policy attempt w T := by
  obtain ⟨a,read,ok,fail⟩ := h
  have live := PinDraw.live_of_safe (a := a) vk extra ok.live
  rw [safe,DrawPins.ActualSafe,DrawPins.safe_iff,rows,← z_eq,← b_eq,← g_eq] at fail
  by_cases pinBad : pin sys policy (tree sys extra outside T) a.batch.preamble
      (PinDraw.z sys extra outside vk a T)
  · left;left
    refine ⟨a,read,ok.valid,live,?_⟩
    simp only [first_tree]
    exact pinBad
  have disj := not_and_or.mp (not_and.mp fail pinBad)
  rcases disj with beta | gamma
  · left;right
    refine ⟨a,read,ok,?_⟩
    simp only [other_tree]
    exact ⟨ok.valid,pinBad,not_not.mp beta⟩
  · right
    refine ⟨a,read,ok,?_⟩
    simp only [other_tree]
    exact ⟨ok.valid,pinBad,not_not.mp gamma⟩

variable [Fintype W] (A : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ)
  (prepared : Profile.prepared sys b = true)
  (fixed : FixedKey.check (Profile.capped sys) b = true)
  (room : PrefixChain.cap sys b ≤ span sys extra)

include prepared fixed room in
theorem charge :
    Qrom.probability A Qrom.xor Q (escapes sys extra b vk outside policy attempt) ≤
      PinPrice.total sys b Q := by
  have u : Qrom.probability A Qrom.xor Q (zMiss sys extra b vk outside policy attempt) ≤
      Linked.price Q (PinPrice.zRate b) :=
    PinDraw.bound sys extra b vk outside
      (fun G => pin sys policy (frozen sys extra outside (PinDraw.embed sys extra) G))
      (PinPrice.z_nonneg b) (fun _ => first_rate sys b policy prepared _) attempt fixed
      (le_trans (le_max_left ..) room) A Q
  have v : Qrom.probability A Qrom.xor Q (betaMiss sys extra b vk outside policy attempt) ≤
      Chain.price Q 3 (PinPrice.betaRate b) :=
    PrefixChain.second_bound sys extra b vk outside attempt A Q fixed
      (PinPrice.beta_nonneg b)
      (fun G => second sys b policy (frozen sys extra outside (PrefixChain.embed sys extra 2) G))
      (fun _ => second_rate sys b policy _)
  have w : Qrom.probability A Qrom.xor Q (gammaMiss sys extra b vk outside policy attempt) ≤
      Chain.price Q 4 (PinPrice.gammaRate sys b) :=
    PrefixChain.third_bound sys extra b vk outside attempt A Q fixed
      (PinPrice.gamma_nonneg sys b)
      (fun G => third sys b policy (frozen sys extra outside (PrefixChain.embed sys extra 3) G))
      (fun _ => third_rate sys b policy _)
  have first := Qrom.probability_split A Qrom.xor Q
    (fun y T => zMiss sys extra b vk outside policy attempt y T ∨
      betaMiss sys extra b vk outside policy attempt y T)
    (zMiss sys extra b vk outside policy attempt) (betaMiss sys extra b vk outside policy attempt)
    (fun _ _ h => h)
  exact (Qrom.probability_split A Qrom.xor Q _ _ _
    (cases sys extra b vk outside policy attempt)).trans
      (add_le_add (first.trans (add_le_add u v)) w)

end Cryptix.CertiAkita.V7.PrefixPrice
