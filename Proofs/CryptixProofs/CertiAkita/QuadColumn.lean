import CryptixProofs.CertiAkita.QuadColumnAxes
import CryptixProofs.CertiAkita.QuadColumnMixer

/-!
# Quadratic mixer event from an accepted axis check

If the reported moments equal the true signed diagonals, any unequal
AIR column forces the fixed-row mixer event. This step does not infer
correctness of the reported diagonals from acceptance alone.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadColumn

open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkAxis (Axes targets)
open LinkDigest (Seed)
open LinkCoin (air? GoldRow golds)
open QuadWire (Header)

theorem mixer_bad {X : Source} {A : WhirHashOracle} {x : WideAir.Public} {s : Seed}
    {v : GoldRow} {o : OuterAirTransparentResult} {t : Header} {a : Axes}
    (selected : LinkAxis.nv? o.zWhir.size = some t.nv)
    (axes : QuadKernel.axes? t o = some a)
    (correct : LinkLift.unflatten t.moments =
      QuadDot.moments (matrix X (toP3Digest s.root) t.nv) a)
    (air : air? A x s = some o) (draw : golds v = some t.gold)
    (wrong : ∃ i, targets o i ≠ values X (toP3Digest s.root) t.nv o i) : MixerBad X A x s v :=
  ⟨o,t.nv,air,selected,t.gold,draw,wrong,combine_eq X _ selected axes correct⟩

end Cryptix.CertiAkita.QuadColumn
