import CryptixProofs.CertiAkita.V7PinLoss

/-!
# Discharge the live pinning and lookup part of the physical batch

The original prover and attempted body appear on both sides. Any
remaining violation must occur at an actual checked shard. The
α, ζ and opening predicates all use the same preamble, commitment
interpretation, absorbed roots and measured proof data.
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

def shard (a : Sponge.Attempt) (T : World sys extra) :=
  let S := Profile.capped sys
  let H := physical sys extra outside T
  let com := rows sys extra outside policy a T
  let θ := (Profile.schedule sys).physicalTheta
  DrawPins.AlphaBad S vk a H com θ ∨ DrawPins.ZetaBad S vk a H com θ ∨
    DrawPins.PcsBad S vk a H com θ

def accepted (a : Sponge.Attempt) (T : World sys extra) :=
  Profile.covered sys b a = true ∧
    WireHash.execute (Profile.capped sys) vk a (physical sys extra outside T) = true ∧
    ¬ Physical.Aborted (WireHash.feed sys extra outside T)

def unresolved (w : W) (T : World sys extra) :=
  ∃ a, attempt w = some a ∧ accepted sys extra b vk outside a T ∧
    safe sys extra vk outside policy a T ∧ shard sys extra vk outside policy a T

variable (one : b.shards = 1) (prepared : Profile.prepared sys b = true)
  (fixed : FixedKey.check (Profile.capped sys) b = true)
  (room : PrefixChain.cap sys b ≤ span sys extra)

include one prepared fixed room in
theorem split (w : W) (T : World sys extra)
    (h : WireHash.live_missing sys extra outside b vk attempt w T) :
    escapes sys extra b vk outside policy attempt w T ∨
      unresolved sys extra b vk outside policy attempt w T := by
  obtain ⟨⟨a,read,fit,yes,missing⟩,live⟩ := h
  by_cases passed : safe sys extra vk outside policy a T
  · exact .inr ⟨a,read,⟨fit,yes,live⟩,passed,
      DrawPins.sampled_rounds prepared fixed yes passed missing⟩
  · exact .inl ⟨a,read,PrefixChain.ready sys extra b vk outside a one fit fixed room live yes,passed⟩

include one prepared fixed room in
theorem physical_bound [Fintype W] (A : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ) :
    Qrom.probability A Qrom.xor Q (WireHash.live_missing sys extra outside b vk attempt) ≤
      PinPrice.total sys b Q +
      Qrom.probability A Qrom.xor Q (unresolved sys extra b vk outside policy attempt) :=
  (Qrom.probability_split A Qrom.xor Q _ _ _
    (split sys extra b vk outside policy attempt one prepared fixed room)).trans
      (add_le_add (charge sys extra b vk outside policy attempt A Q prepared fixed room) le_rfl)

def ShardLimit (Q : ℕ) (ε : ℝ) :=
  ∀ (U : Type) [Fintype U] (read : U → Option Sponge.Attempt)
    (A : Qrom.Prover (Right sys extra) Reply U),
    Qrom.probability A Qrom.xor Q (unresolved sys extra b vk outside policy read) ≤ ε

include one prepared fixed room in
theorem live (Q N : ℕ)
    (residual : ShardLimit sys extra b vk outside policy Q (PinPrice.remaining sys b Q N)) :
    WireHash.LiveLimit sys extra b vk outside Q (193/256 * WireHash.share N) := by
  refine PinPrice.live (r := PinPrice.remaining sys b Q N) le_rfl ?_
  intro U _ read A
  exact (physical_bound sys extra b vk outside policy read one prepared fixed room A Q).trans
    (add_le_add le_rfl (residual U read A))

end Cryptix.CertiAkita.V7.PrefixPrice
