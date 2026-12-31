import CryptixProofs.CertiAkita.V7TensorDomain

/-!
# Earlier squeezes in the larger tensor domain

The 41-counter prefix decoder can be used even though 1,280 counters
are now active. Splitting the physical table again preserves every
entry. Its side information may depend on some of those counters,
but the earlier squeeze inputs and the seed it uses are common to
all active assignments.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery.Wide

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent prev Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixChain (put put_prev put_parent x₁ x₂ x₃ x₄ parent)

variable (sys : System5) (extra : ℕ) (G : Side sys extra) (F : Active sys extra)

def narrow := Restriction.outside (PrefixChain.embed sys extra 6) (world sys extra G F)

def lanes : PrefixChain.Active sys extra
  | .inl m => F (.inl m)
  | .inr (p,i) => F (.inr (p,Fin.castLE (by decide) i))

theorem split :
    PrefixChain.world sys extra 6 (narrow sys extra G F) (lanes sys extra F) =
      world sys extra G F := by
  funext x
  unfold PrefixChain.world
  by_cases h : x ∈ Set.range (PrefixChain.embed sys extra 6)
  · obtain ⟨i,rfl⟩ := h
    rw [Restriction.merge_on]
    rcases i with m | ⟨p,j⟩
    · exact (Restriction.merge_on (embed sys extra) G F (.inl m)).symm
    · exact (Restriction.merge_on (embed sys extra) G F
        (.inr (p,Fin.castLE (by decide : 40+1 ≤ 1279+1) j))).symm
  · exact Restriction.merge_off _ _ _ ⟨x,h⟩

theorem side_seed :
    narrow sys extra G F (PrefixChain.seed sys extra 6) = G (seed sys extra) :=
  Restriction.merge_off _ G F (seed sys extra)

variable (outside : Table)

theorem transcript_eq :
    PrefixChain.transcript sys extra 6 outside (narrow sys extra G F) (lanes sys extra F) =
      transcript sys extra outside G F := by
  rw [PrefixChain.transcript,split,transcript]

theorem side_prior {t : UInt64} (ne : t ≠ 6) (d : Reply) :
    PrefixChain.prior sys extra outside 6 (narrow sys extra G F) t d =
      OpeningDraw.read (LookupDraw.streamAt (frozen sys extra outside G) t (toP3Digest d)) := by
  rw [PrefixChain.prior_eq _ _ _ _ _ (lanes sys extra F) ne,transcript_eq]
  apply congrArg OpeningDraw.read
  funext i
  exact congrArg ofP3Digest (other sys extra outside G F ne _ _).symm

/-- Choose one fixed completion for the earlier field reads. -/
def priorSide := narrow sys extra G (fun _ => Cryptix.CertiBlake2b.Digest64.zero)

theorem prior_eq {t : UInt64} (ne : t ≠ 6) :
    PrefixChain.prior sys extra outside 6 (narrow sys extra G F) t =
      PrefixChain.prior sys extra outside 6 (priorSide sys extra G) t := by
  funext d
  rw [priorSide,side_prior _ _ _ _ _ ne,side_prior _ _ _ _ _ ne]

theorem third_eq :
    PrefixChain.third sys extra outside 6 (narrow sys extra G F) =
      PrefixChain.third sys extra outside 6 (priorSide sys extra G) := by
  funext d
  rw [PrefixChain.third,PrefixChain.third,prior_eq _ _ _ _ _ (by decide : 2 ≠ (6:UInt64))]

theorem fourth_eq (a : Sponge.Attempt) :
    PrefixChain.fourth sys extra outside a 6 (narrow sys extra G F) =
      PrefixChain.fourth sys extra outside a 6 (priorSide sys extra G) := by
  funext d
  unfold PrefixChain.fourth PrefixChain.priorExt
  rw [prior_eq _ _ _ _ _ (by decide : 3 ≠ (6:UInt64))]

theorem decode_eq (vk : Digest64) :
    PrefixChain.decode sys extra vk outside 6 (narrow sys extra G F) =
      PrefixChain.decode sys extra vk outside 6 (priorSide sys extra G) := by
  funext a b c d
  unfold PrefixChain.decode PrefixChain.parse
  rw [prior_eq _ _ _ _ _ (by decide : 1 ≠ (6:UInt64)),prior_eq _ _ _ _ _ (by decide : 2 ≠ (6:UInt64))]

end Cryptix.CertiAkita.V7.Recovery.Wide
