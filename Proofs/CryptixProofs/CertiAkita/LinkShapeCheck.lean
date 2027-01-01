import CryptixProofs.CertiAkita.LinkShapeCheckTest

/-!
# Oracle replay to the twenty-column conclusion

The remaining alternatives are an incorrect PCS evaluation, a
quadratic sum-check miss or a fault at the explicit strategy sample.
This theorem is pointwise and assigns no oracle-query price.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkShapeCheck

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Fp128.Ext (scalar)
open LinkWire (Transcript)
open LinkAxis (Axes mixer columnValue targets)
open LinkCombined (Matrix Strategy Matches SumcheckMiss Fault Outcome sample sampleSigns atWeight)

variable {H : LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Digest64}
  {t : Transcript} {a : Axes} {o : OuterAirTransparentResult} {value : Fp128.F}

theorem opened_outcome (h : LinkGame.Receipt H nv ctx root air wire t)
    (axes : LinkAxis.Receipt t o a) (checked : LinkKernel.check t a value = true)
    (X : Matrix t) (c : Strategy t) (agrees : Matches t a (c (mixer t)))
    (opened : scalar value = LinkCombined.mle t X) :
    SumcheckMiss t X (atWeight t a (sampleSigns t)) ∨
    Fault axes.domain X c (mixer t,sample t) ∨
    ((∀ i j, LinkSign.Small (4 * X i j)) ∧ ∀ k, targets o k = columnValue axes.domain X k) := by
  rcases miss_or_test h axes checked X c agrees opened with miss | test
  · exact .inl miss
  right
  by_cases good : LinkCombined.Correct X (c (mixer t)) (sample t).1
  · have same := LinkCombined.correct_target (fixed h agrees) axes good
    by_cases wrong : LinkCombined.Wrong axes.domain X
    · left
      left
      refine ⟨wrong,?_⟩
      rw [LinkAxis.combine_mixer,← LinkAxis.weighted_at,LinkAxis.highAt_mixer]
      exact same
    · exact .inr ⟨good.1,fun k => not_ne_iff.mp fun ne => wrong ⟨k,ne⟩⟩
  · exact .inl (.inr ⟨test,(LinkCombined.invalid_iff ..).mpr good⟩)

theorem outcome (h : LinkGame.Receipt H nv ctx root air wire t)
    (axes : LinkAxis.Receipt t o a) (checked : LinkKernel.check t a value = true)
    (X : Matrix t) (c : Strategy t) (agrees : Matches t a (c (mixer t))) :
    Outcome axes value X c := by
  by_cases opened : scalar value = LinkCombined.mle t X
  · exact .inr (opened_outcome h axes checked X c agrees opened)
  · exact .inl opened

theorem replay_outcome (parsed : LinkGame.replay? H nv ctx root air wire = some t)
    (read : LinkAxis.axes? t o = some a) (checked : LinkKernel.check t a value = true)
    (X : Matrix t) (c : Strategy t) (agrees : Matches t a (c (mixer t))) :
    Outcome (LinkAxis.axes_receipt read) value X c :=
  outcome (LinkGame.replay_receipt parsed) (LinkAxis.axes_receipt read) checked X c agrees

end Cryptix.CertiAkita.LinkShapeCheck
