import CryptixProofs.CertiAkita.V7PcsStep
import CryptixProofs.CertiAkita.V7PcsPartCause

/-!
# Split a failed PCS claim using its executed opening transcript

The frame is built from the actual first shard. Shape proofs are
irrelevant, and both the measured attempt and that shard are unique.
The charged events are therefore disjoint even for an adaptive prover.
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

open PinDraw (World)

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
    (outside : Table) (policy : Interpret)
    {W : Type} (read : W → Option Sponge.Attempt)

def located (f : Frame) (com : Rows) (θ : ℝ) (c : Site) :=
  ∃ shape : f.Shape, f.Restored shape ∧
    (f.actual shape).BadClaims com θ ∧ cause (f.actual shape) com θ = c ∧
      evidence (f.actual shape) com θ c

def part (c : Site) (w : W) (T : World sys extra) :=
  ∃ a hdr π, read w = some a ∧ PrefixPrice.accepted sys extra b vk outside a T ∧
    PrefixPrice.safe sys extra vk outside policy a T ∧
    ¬PrefixPrice.mainMiss sys extra vk outside policy a T ∧
    a.batch.preamble.headers[0]? = some hdr ∧ a.batch.proofs[0]? = some π ∧
    located (PcsStep.frame (Profile.capped sys) vk a (physical sys extra outside T) 0 π)
      (rows sys extra outside policy a T) (Profile.schedule sys).physicalTheta c

theorem unique (w : W) (T : World sys extra) (c d : Site)
    (hc : part sys extra b vk outside policy read c w T)
    (hd : part sys extra b vk outside policy read d w T) : c = d := by
  obtain ⟨a,_,π,ha,_,_,_,_,hp,shape,_,_,rfl,_⟩ := hc
  obtain ⟨a',_,π',ha',_,_,_,_,hp',h⟩ := hd
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  obtain ⟨_,_,_,eq,_⟩ := h
  exact eq

variable (fixed : FixedKey.check (Profile.capped sys) b = true) (one : b.shards = 1)
include fixed one

theorem complete (w : W) (T : World sys extra) :
    PrefixPrice.pcsOnly sys extra b vk outside policy read w T ↔
      ∃ c, part sys extra b vk outside policy read c w T := by
  have upper := (Profile.schedule sys).physical_range.2
  constructor
  · rintro ⟨a,ha,ok,safe,good,bad⟩
    have event := (PcsStep.event_iff fixed one ok.1 ok.2.1 upper).mpr bad
    obtain ⟨hdr,π,hh,hp,shape,restored,residual⟩ := event
    exact ⟨_,a,hdr,π,ha,ok,safe,good,hh,hp,shape,restored,residual.1,rfl,classify _ _ _ residual⟩
  · rintro ⟨_,a,hdr,π,ha,ok,safe,good,hh,hp,shape,restored,bad,_⟩
    refine ⟨a,ha,ok,safe,good,(PcsStep.event_iff fixed one ok.1 ok.2.1 upper).mp
      ⟨hdr,π,hh,hp,shape,restored,?_⟩⟩
    exact Run.split _ _ _ bad restored.final restored.range

theorem price [Fintype W] (A : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ) :
    Qrom.probability A Qrom.xor Q (PrefixPrice.pcsOnly sys extra b vk outside policy read) =
      ∑ c, Qrom.probability A Qrom.xor Q (part sys extra b vk outside policy read c) :=
  Qrom.partition A Qrom.xor Q _ _ (complete sys extra b vk outside policy read fixed one)
    (unique sys extra b vk outside policy read)

end Cryptix.CertiAkita.V7.PcsPart
