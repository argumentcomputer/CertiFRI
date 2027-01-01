import CryptixProofs.CertiAkita.LinkShapeCheckKernel
import CryptixProofs.CertiAkita.LinkOutcome

/-!
# Fixed-sample bridge for the oracle-parameterized link

The strategy's values must agree with the observed public axes,
moments and reports on this path. All four challenges come from the
receipt's actual sample. Agreement on a path is kept separate from
any distributional claim.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkShapeCheck

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Fp128.Ext (scalar)
open LinkWire (Transcript)
open LinkAxis (Axes Index mixer)
open LinkCombined (Matrix Strategy Claims Sample Matches Fixed Test SumcheckMiss
  sample sampleSigns atWeight)

variable {H : LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Digest64}
  {t : Transcript} {a : Axes} {o : OuterAirTransparentResult} {value : Fp128.F}

theorem fixed (h : LinkGame.Receipt H nv ctx root air wire t)
    {c : Claims (Index t) (Index t) BookSum.K} (agrees : Matches t a c) :
    Fixed t a c (sample t) :=
  ⟨LinkCombined.sample_signs_shape t (selected h),agrees.1,agrees.2.1,
    agrees.2.2.1,agrees.2.2.2,rfl,rfl,rfl⟩

theorem test_iff_sum (h : LinkGame.Receipt H nv ctx root air wire t)
    {c : Claims (Index t) (Index t) BookSum.K} {x : Sample (Index t) (Index t) BookSum.K}
    (m : Fixed t a c x) (X : Matrix t) :
    Test X c x ↔ LinkKernel.claim t = LinkCombined.dot X (atWeight t a x.1.1) := by
  simp only [Test,m.a,m.b,m.moments,m.reports,m.r,m.s,m.w]
  rw [LinkKernel.claim,LinkCombined.dot,atWeight,LinkCombined.public_sum]
  exact ⟨fun pass => pass.2.2,fun eq => ⟨moments_bounded h,report_bound h,eq⟩⟩

theorem test_iff_strategy (h : LinkGame.Receipt H nv ctx root air wire t)
    (X : Matrix t) (c : Strategy t) (agrees : Matches t a (c (mixer t))) :
    Test X (c (mixer t)) (sample t) ↔
      LinkKernel.claim t = LinkCombined.dot X (atWeight t a (sampleSigns t)) :=
  test_iff_sum h (fixed h agrees) X

theorem miss_or_test (h : LinkGame.Receipt H nv ctx root air wire t)
    (axes : LinkAxis.Receipt t o a) (checked : LinkKernel.check t a value = true)
    (X : Matrix t) (c : Strategy t) (agrees : Matches t a (c (mixer t)))
    (opened : scalar value = LinkCombined.mle t X) :
    SumcheckMiss t X (atWeight t a (sampleSigns t)) ∨ Test X (c (mixer t)) (sample t) := by
  by_cases exactSum : LinkKernel.claim t = LinkCombined.dot X (atWeight t a (sampleSigns t))
  · exact .inr ((test_iff_strategy h X c agrees).mpr exactSum)
  · exact .inl ⟨exactSum,endpoint h axes checked X opened⟩

theorem miss_or_correct (h : LinkGame.Receipt H nv ctx root air wire t)
    (read : LinkAxis.axes? t o = some a) (checked : LinkKernel.check t a value = true)
    (X : Matrix t) (c : Strategy t) (agrees : Matches t a (c (mixer t)))
    (opened : scalar value = LinkCombined.mle t X) :
    SumcheckMiss t X (atWeight t a (sampleSigns t)) ∨ Test X (c (mixer t)) (sample t) :=
  miss_or_test h (LinkAxis.axes_receipt read) checked X c agrees opened

/-- When the test fails, the wrong initial sum and the correct
endpoint refer to one explicit degree-two reference function. -/
theorem failed_test (h : LinkGame.Receipt H nv ctx root air wire t)
    (read : LinkAxis.axes? t o = some a) (checked : LinkKernel.check t a value = true)
    (X : Matrix t) (c : Strategy t) (agrees : Matches t a (c (mixer t)))
    (opened : scalar value = LinkCombined.mle t X) (fail : ¬ Test X (c (mixer t)) (sample t)) :
    let f := LinkCube.product X (atWeight t a (sampleSigns t))
    LinkCube.LowDegree t.nv f ∧ LinkKernel.claim t ≠ LinkCube.cube f t.nv [] ∧
      ∃ last, LinkKernel.Replay t.nv t last ∧ scalar last = f (t.point.toList.map scalar) := by
  have miss := (miss_or_correct h read checked X c agrees opened).resolve_right fail
  exact ⟨LinkCube.degree_shape t (selected h) (point_size h) _ _,
    (LinkCube.miss_shape t (selected h) (point_size h) _ _).mp miss⟩

end Cryptix.CertiAkita.LinkShapeCheck
