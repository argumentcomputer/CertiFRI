import CryptixProofs.CertiAkita.V7MainTests

/-!
# The one-shard physical event remaining at the PCS

The residual consists of an accepted, covered and live output with
no charged field transition and a failed opening claim. It contains
neither a missing-witness premise nor a quantified prover or extractor.
Every conjunct uses the same interpretation of rows and the same
physical table.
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

def mainMiss (a : Sponge.Attempt) (T : World sys extra) :=
  let S := Profile.capped sys
  let H := physical sys extra outside T
  let com := rows sys extra outside policy a T
  let θ := (Profile.schedule sys).physicalTheta
  DrawPins.AlphaBad S vk a H com θ ∨ DrawPins.ZetaBad S vk a H com θ

def pcsOnly (w : W) (T : World sys extra) :=
  ∃ a, attempt w = some a ∧ accepted sys extra b vk outside a T ∧
    safe sys extra vk outside policy a T ∧ ¬mainMiss sys extra vk outside policy a T ∧
    DrawPins.PcsBad (Profile.capped sys) vk a (physical sys extra outside T)
      (rows sys extra outside policy a T) (Profile.schedule sys).physicalTheta

variable (one : b.shards = 1) (prepared : Profile.prepared sys b = true)
  (fixed : FixedKey.check (Profile.capped sys) b = true)
  (room : PrefixChain.cap sys b ≤ span sys extra)

private theorem loaded {a : Sponge.Attempt} {T : World sys extra}
    {P : ℕ → DrawPins.Header → DrawPins.Shard → Prop}
    (ok : Ready sys extra b vk outside a T)
    (hit : DrawPins.AtShard (Profile.capped sys) vk a (physical sys extra outside T) P) :
    ∃ hdr π, Loaded sys extra vk outside a b T hdr π := by
  obtain ⟨i,hdr,π,head,proof,shape,_⟩ := hit
  have lt := (Array.getElem?_eq_some_iff.mp head).choose
  have count := ok.valid.one
  have eq : i = 0 := by omega
  subst i
  exact ⟨hdr,π,ok,head,proof,shape⟩

attribute [local irreducible] WireHash.execute WireHash.feed DrawPins.main
  MainRate.alphaMiss MainRate.zetaMiss

include one fixed room in
theorem split_main (w : W) (T : World sys extra)
    (h : unresolved sys extra b vk outside policy attempt w T) :
    (alphaMiss sys extra b vk outside policy attempt w T ∨
      zetaMiss sys extra b vk outside policy attempt w T) ∨
    pcsOnly sys extra b vk outside policy attempt w T := by
  obtain ⟨a,read,ha,hs,all⟩ := h
  by_cases miss : mainMiss sys extra vk outside policy a T
  · left
    obtain ⟨fit,yes,live⟩ := ha
    have ok := PrefixChain.ready sys extra b vk outside a one fit fixed room live yes
    rcases miss with bad | bad
    · obtain ⟨hdr,π,l⟩ := loaded sys extra b vk outside ok bad
      refine .inl ⟨a,hdr,π,read,l,?_⟩
      simp only [other_tree]
      exact ⟨l.header,(MainRate.alpha_bad_iff one fit yes l.head l.proof).mp bad⟩
    · obtain ⟨hdr,π,l⟩ := loaded sys extra b vk outside ok bad
      refine .inr ⟨a,hdr,π,read,l,?_⟩
      simp only [other_tree]
      exact ⟨l.header,(MainRate.zeta_bad_iff one fit yes l.head l.proof).mp bad⟩
  · refine .inr ⟨a,read,ha,hs,miss,?_⟩
    rcases all with bad | bad | fail
    · exact (miss (.inl bad)).elim
    · exact (miss (.inr bad)).elim
    · exact fail

include one prepared fixed room in
theorem through_zeta [Fintype W] (A : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ) :
    Qrom.probability A Qrom.xor Q (WireHash.live_missing sys extra outside b vk attempt) ≤
      MainPrice.total sys b Q +
      Qrom.probability A Qrom.xor Q (pcsOnly sys extra b vk outside policy attempt) := by
  apply (physical_bound sys extra b vk outside policy attempt one prepared fixed room A Q).trans
  rw [MainPrice.total,add_assoc (PinPrice.total ..),add_assoc]
  exact add_le_add le_rfl ((Qrom.probability_split A Qrom.xor Q _ _ _
    (split_main sys extra b vk outside policy attempt one fixed room)).trans
      (add_le_add (charge_main sys extra b vk outside policy attempt prepared fixed A Q) le_rfl))

def PcsLimit (Q : ℕ) (ε : ℝ) :=
  ∀ (U : Type) [Fintype U] (read : U → Option Sponge.Attempt)
    (A : Qrom.Prover (Right sys extra) Reply U),
    Qrom.probability A Qrom.xor Q (pcsOnly sys extra b vk outside policy read) ≤ ε

include one prepared fixed room in
theorem live_of_pcs (Q N : ℕ) {r : ℝ} (enough : r ≤ MainPrice.remaining sys b Q N)
    (bound : PcsLimit sys extra b vk outside policy Q r) :
    WireHash.LiveLimit sys extra b vk outside Q (193/256 * WireHash.share N) := by
  refine MainPrice.live enough ?_
  intro U _ read A
  exact (through_zeta sys extra b vk outside policy read one prepared fixed room A Q).trans
    (add_le_add le_rfl (bound U read A))

end Cryptix.CertiAkita.V7.PrefixPrice
