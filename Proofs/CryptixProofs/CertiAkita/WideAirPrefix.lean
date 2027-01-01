import CryptixProofs.CertiAkita.WideAirPrefixSpec

/-!
# Bind the wide PCS root and LogUp challenges to one receipt

The public context selects the shape, schedule and initial challenger.
The root at bytes 4 through 67 must equal the commitment digest parsed
from the PCS frame. This conclusion is independent of whether a later
proof can authenticate the resulting twenty opening claims.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.WideAirPrefix

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Ext5Air (MacroRow)
open Cryptix.CertiWHIR.Blake2b512Air (ShiftIn)

open WideAir (Public Shape Obligations prepareWith)

/-- All transcript evidence is from one execution of the shared AIR
section on the verifier's exact public entries. -/
structure Receipt (H : WhirHashOracle) (x : Public) (ctx air : ByteArray)
    (s : Shape) (root : Digest64) (α β : GoldilocksExt5) : Prop where
  gkr : Prefix H s.params ctx (WideAir.entries x) air root α β

variable {H : WhirHashOracle} {x : Public} {ctx pcs air : ByteArray}
    {s : Shape} {root : Digest64} {α β : GoldilocksExt5}

namespace Receipt

variable (h : Receipt H x ctx air s root α β)
include h

theorem rootRead :
    ∃ c₀ c₁ : TwoCursor, TwoCursor.init air = some (.transparent,c₀) ∧
      c₀.readFrontDigest64 = some (c₁,root) := by
  obtain ⟨c₀,c₁,_,_,_,_,_,_,_,_,init,read,_⟩ := h.gkr
  exact ⟨c₀,c₁,init,read⟩

theorem draws :
    ∃ ch₂ ch₃ : V7Challenger,
      sampleChallengeExt5With H ((initAirChallengerWith H s.params ctx).observeDigest64 root) =
        some (ch₂,α) ∧ sampleChallengeExt5With H ch₂ = some (ch₃,β) := by
  obtain ⟨_,_,ch₂,ch₃,_,_,_,_,_,_,_,_,first,second,_⟩ := h.gkr
  exact ⟨ch₂,ch₃,first,second⟩

theorem signed :
    ∃ rat, computeSignedPubRat α β (WideAir.entries x) = some rat := by
  obtain ⟨_,_,_,_,rat,_,_,_,_,_,_,_,_,_,eq,_⟩ := h.gkr
  exact ⟨rat,eq⟩

theorem unique {a b : GoldilocksExt5} (other : Receipt H x ctx air s root a b) :
    α = a ∧ β = b := by
  obtain ⟨ch,_,first,second⟩ := h.draws
  obtain ⟨ch',_,first',second'⟩ := other.draws
  obtain ⟨same,eq⟩ := Prod.mk.inj (Option.some.inj (first.symm.trans first'))
  subst ch'
  exact ⟨eq,(Prod.mk.inj (Option.some.inj (second.symm.trans second'))).2⟩

theorem rootBytes :
    68 ≤ air.size ∧ air[0]! = 0xF9 ∧ air[1]! = 0x04 ∧
      air[2]! = 0x00 ∧ air[3]! = 0x06 ∧
      Digest64.ofBytes? (air.extract 4 68) = some root := by
  obtain ⟨c₀,c₁,init,read⟩ := h.rootRead
  obtain ⟨_,h₀,h₁,h₂,h₃,eq⟩ :=
    (Cryptix.CertiWHIR.Exec.Refines.twoCursor_init_transparent_iff air c₀).mp init
  subst c₀
  unfold TwoCursor.readFrontDigest64 TwoCursor.readFrontBytes at read
  rcases Option.bind_eq_some_iff.mp read with ⟨⟨_,bs⟩,chunk,parsed⟩
  split at chunk
  · rename_i size
    have bound : 68 ≤ air.size := of_decide_eq_true (Bool.and_eq_true_iff.mp size).1
    have bytes : air.extract 4 68 = bs := (Prod.mk.inj (Option.some.inj chunk)).2
    rcases Option.bind_eq_some_iff.mp parsed with ⟨d,hd,result⟩
    have same : d = root := (Prod.mk.inj (Option.some.inj result)).2
    exact ⟨bound,h₀,h₁,h₂,h₃,by rw [bytes,hd,same]⟩
  · cases chunk

end Receipt

theorem replay {out : OuterAirTransparentResult} (ok : WideAir.replay H x s air = some out) :
    ∃ α β, Receipt H x (WideAir.context x s) air s out.root0 α β := by
  unfold WideAir.replay at ok
  obtain ⟨α,β,record⟩ := spec ok
  exact ⟨α,β,⟨record⟩⟩

variable {o : Obligations} (ok : prepareWith H x ctx pcs air = some o)
include ok

theorem prepared :
    ∃ α β, Receipt H x ctx air o.shape o.pcs.root α β := by
  have ctxEq := (WideAir.prepared ok).2.1
  obtain ⟨_,_,run,rootEq,_⟩ :=
    (WideAir.prepare_iff H x ctx pcs air o.shape o.pcs o.air).mp ok
  rw [←ctxEq,←rootEq]
  exact replay run

theorem prepared_full :
    o.shape.valid = true ∧ WideAir.context x o.shape = ctx ∧
      WideAir.readFrame? o.shape ctx pcs = some o.pcs ∧
      WideAir.replay H x o.shape air = some o.air ∧
      o.air.root0 = o.pcs.root ∧ o.air.zWhir.size = o.shape.logN ∧ o.air.targets.size = 20 ∧
      ∃ α β, Receipt H x ctx air o.shape o.pcs.root α β := by
  obtain ⟨valid,canonical,frame,_⟩ := WideAir.prepared ok
  obtain ⟨_,_,run,rootEq,n,m⟩ :=
    (WideAir.prepare_iff H x ctx pcs air o.shape o.pcs o.air).mp ok
  exact ⟨valid,canonical,frame,run,rootEq,n,m,prepared ok⟩

end Cryptix.CertiAkita.WideAirPrefix
