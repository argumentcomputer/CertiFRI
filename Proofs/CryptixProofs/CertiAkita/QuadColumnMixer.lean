import CryptixProofs.CertiAkita.QuadColumnData

/-!
# Fixed-row quintic mixer bound for p275 cells

Condition on the AIR oracle, seed query and source. The values and
targets are fixed by that data. A mismatch that agrees after mixing
is a root of a nonzero polynomial of degree at most nineteen.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadColumn

open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Cryptix.CertiFRI.P3 (GoldilocksExt5)
open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiWHIR (WhirHashOracle)
open LinkAxis (targets combine)
open LinkDigest (Seed)
open LinkCoin (air? GoldRow golds gold_mismatch)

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

end Cryptix.CertiAkita.QuadColumn
