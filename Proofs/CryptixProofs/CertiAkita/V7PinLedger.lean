import CryptixProofs.CertiAkita.V7ChainBound
import CryptixProofs.CertiAkita.V7PinAdaptive
import CryptixProofs.CertiAkita.V7DrawPinsBalanceRates
import CryptixProofs.CertiAkita.V7DrawPinsBalanceChecks

/-!
# One commitment interpretation for all three physical fields

A fixed interpretation may read the whole physical Merkle function
and the first preamble. It cannot depend on the eventual challenges,
the proof suffix or the query log of the prover. The same interpretation
is used for pinning, both lookup tests and the remaining shard check.
No assertion about its consistency with later openings is made here.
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

abbrev Tree := Merkle.Query → Digest64
abbrev Interpret := Tree → Pre → DrawPins.Rows

variable (sys : System5) (extra : ℕ) (outside : Table)

def physical (T : World sys extra) := WireHash.only (Profile.capped sys) extra outside T
def tree (T : World sys extra) := WireHash.merklePart (physical sys extra outside T)

section Freeze

variable {D : Type} (e : D ↪ Right sys extra)

def frozen (G : Restriction.Extra e → Reply) :=
  tree sys extra outside (Restriction.merge e G (fun _ => Cryptix.CertiBlake2b.Digest64.zero))

theorem unchanged
    (separate : ∀ q (fit : (WireHash.label (.inr (.inl q))).2.size ≤ span sys extra),
      WireHash.rest (Profile.capped sys) extra (.inl q) fit ∉ Set.range e)
    (T : World sys extra) :
    frozen sys extra outside e (Restriction.outside e T) = tree sys extra outside T := by
  funext q
  let key := WireHash.label (.inr (.inl q))
  let U := Restriction.merge e (Restriction.outside e T)
    (fun _ => Cryptix.CertiBlake2b.Digest64.zero)
  change toP3Digest (physical sys extra outside U key) = toP3Digest (physical sys extra outside T key)
  by_cases fit : key.2.size ≤ span sys extra
  · let p := WireHash.rest (Profile.capped sys) extra (.inl q) fit
    have read (B : World sys extra) : physical sys extra outside B key = B p := by
      let f := Sum.elim (fun _ : OuterAir.Paired.Public.Domain => (default : Reply)) B ∘
        (WireHash.reorder (Profile.capped sys) extra).symm
      change WireHash.extend outside f p.val.val = _
      rw [WireHash.extend_at]
      change f (WireHash.reorder (Profile.capped sys) extra (.inr p)) = _
      simp only [f,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
    rw [read,read]
    exact congrArg toP3Digest (Restriction.merge_off e (Restriction.outside e T)
      (fun _ => Cryptix.CertiBlake2b.Digest64.zero) ⟨p,separate q fit⟩)
  · unfold physical WireHash.only WireHash.oracle WireHash.extend
    unfold span at fit
    rw [dite_eq_right fit,dite_eq_right fit]

end Freeze

theorem first_tree (T : World sys extra) :
    frozen sys extra outside (PinDraw.embed sys extra)
      (Restriction.outside (PinDraw.embed sys extra) T) = tree sys extra outside T :=
  unchanged sys extra outside _ (PinDraw.outside_tree sys extra) T

theorem other_tree (r : UInt64) (T : World sys extra) :
    frozen sys extra outside (PrefixChain.embed sys extra r)
      (Restriction.outside (PrefixChain.embed sys extra r) T) = tree sys extra outside T := by
  refine unchanged sys extra outside _ ?_ T
  intro q fit
  rintro ⟨x,eq⟩
  exact WireHash.apart q (PrefixChain.label sys extra r x)
    (congrArg (fun v : Right sys extra => v.val.val.1) eq.symm)

variable (vk : Digest64) (a : Sponge.Attempt) (T : World sys extra)

theorem z_eq :
    PinDraw.z sys extra outside vk a T =
      (DrawPins.first (Profile.capped sys) vk a (physical sys extra outside T)).toModel := by
  rw [PinDraw.z,Physical.program_eq]
  rfl

theorem b_eq :
    PrefixChain.beta sys extra vk outside a T =
      (DrawPins.second (Profile.capped sys) vk a (physical sys extra outside T)).toModel := rfl

theorem g_eq :
    PrefixChain.gamma sys extra vk outside a T =
      (DrawPins.third (Profile.capped sys) vk a (physical sys extra outside T)).toModel := rfl

end Cryptix.CertiAkita.V7.PrefixPrice
