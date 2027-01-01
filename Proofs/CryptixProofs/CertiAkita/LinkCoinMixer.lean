import CryptixProofs.CertiAkita.LinkCoinColumn
import CryptixProofs.CertiAkita.LinkCoinGold
import CryptixProofs.CertiAkita.LinkOutcome

/-!
# First-stage mixer fault for a fixed public input

The AIR and dimension dispatch have unique outputs at a fixed seed
query. Those outputs determine both vectors before any of the eighty
digest answers in the mixer row are read. Failed AIR dispatches and
exhausted samplers cannot produce this fault.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Cryptix.CertiFRI.P3 (GoldilocksExt5)
open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkAxis (targets combine)
open LinkDigest (Seed)
open LinkPath (Source)

def air? (A : WhirHashOracle) (x : WideAir.Public) (s : Seed) :=
  WideAir.requestWith A x (s.ctx.extract 16 280) (toP3Digest s.root) s.air

def MixerBad (X : Source) (A : WhirHashOracle) (x : WideAir.Public) (s : Seed)
    (v : GoldRow) : Prop :=
  ∃ o nv, air? A x s = some o ∧ LinkAxis.nv? o.zWhir.size = some nv ∧
    ∃ g, golds v = some g ∧
      (∃ i, targets o i ≠ values X (toP3Digest s.root) nv o i) ∧
      combine (targets o) (GoldilocksExt5.ofBasis g).toModel =
        combine (values X (toP3Digest s.root) nv o) (GoldilocksExt5.ofBasis g).toModel

attribute [local irreducible] air? golds values combine

theorem mixer_bad_rate (X : Source) (A : WhirHashOracle) (x : WideAir.Public) (s : Seed) :
    FractionLE (MixerBad X A x s) (19 / (2:ℝ)^300) := by
  by_cases live : ∃ o nv, air? A x s = some o ∧ LinkAxis.nv? o.zWhir.size = some nv ∧
      ∃ i, targets o i ≠ values X (toP3Digest s.root) nv o i
  · obtain ⟨o,nv,read,selected,wrong⟩ := live
    apply (gold_mismatch _ _ wrong).mono_left
    rintro v ⟨o',nv',same,dim,g,draw,_,hit⟩
    obtain rfl := Option.some.inj (same.symm.trans read)
    obtain rfl := Option.some.inj (dim.symm.trans selected)
    exact ⟨g,draw,hit⟩
  · refine (FractionLE.false.mono_right (by positivity : (0 : ℝ) ≤ 19 / 2^300)).mono_left ?_
    rintro v ⟨o,nv,read,dim,_,_,wrong,_⟩
    exact live ⟨o,nv,read,dim,wrong⟩

theorem mixer_bad {X : Source} {A : WhirHashOracle} {x : WideAir.Public} {s : Seed}
    {v : GoldRow} {o : OuterAirTransparentResult} {t : LinkWire.Transcript}
    {h : LinkAxis.Domain t o}
    (collision : LinkCombined.Collision h (LinkPath.matrix X (toP3Digest s.root) t)
      (LinkAxis.mixer t))
    (air : air? A x s = some o) (draw : golds v = some t.gold) : MixerBad X A x s v := by
  refine ⟨o,t.nv,air,(LinkAxis.nv_iff ..).mpr h.modes,t.gold,draw,?_⟩
  rw [values_eq X _ h]
  exact collision

end Cryptix.CertiAkita.LinkCoin
