import CryptixProofs.CertiAkita.LinkCombinedSample

/-!
# Deterministic bridge from the parsed transcript to the link test

The opening premise is the multilinear evaluation of the same fixed
matrix at the parsed point. The kernel premise concerns the executable
public weight at that point. A false initial sum that reaches a true
quadratic endpoint is isolated as a separate event. The theorem does
not assign that event a rate or replace a hash transcript by independent
samples.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiFRI.P3 (Fp5Model)
open LinkSign (K Signs claimed observed mix Bad Good Wrong)
open LinkLift (Diagonals Bounded table evalAt)

open Fp128 (F)
open Fp128.Ext (scalar)
open LinkWire (Transcript Receipt)
open LinkAxis (Axes Index view)


open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)

/-- A false initial product sum ends at the correct product of the
two multilinear extensions along the accepted quadratic history. -/
def SumcheckMiss (t : Transcript) (X Y : Matrix t) : Prop :=
  LinkKernel.claim t ≠ dot X Y ∧
    ∃ last, LinkKernel.Replay t.nv t last ∧ scalar last = mle t X * mle t Y

variable {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript} {axes : Axes}
    {c : Claims (Index t) (Index t) K} {x : Sample (Index t) (Index t) K}
    {o : OuterAirTransparentResult} {value : F}

theorem test_iff_sum (h : Receipt nv ctx root air wire t) (m : Fixed t axes c x)
    (X : Matrix t) :
    Test X c x ↔ LinkKernel.claim t = dot X (atWeight t axes x.1.1) := by
  simp only [Test,m.a,m.b,m.moments,m.reports,m.r,m.s,m.w]
  rw [LinkKernel.claim,dot,atWeight,public_sum]
  constructor
  · exact fun good => good.2.2
  · exact fun equal => ⟨h.moments_bounded,h.report_bound,equal⟩

theorem test_iff_initial (h : Receipt nv ctx root air wire t) (m : Fixed t axes c x)
    (X : Matrix t) :
    Test X c x ↔ scalar (LinkKernel.initial t) = dot X (atWeight t axes x.1.1) := by
  rw [LinkKernel.initial_receipt h,test_iff_sum h m]

theorem check_or_miss (h : Receipt nv ctx root air wire t) (m : Fixed t axes c x)
    (X : Matrix t) (checked : LinkKernel.check t axes value = true)
    (opened : scalar value = mle t X) (weight : WeightExact t axes x.1.1) :
    Test X c x ∨ SumcheckMiss t X (atWeight t axes x.1.1) := by
  obtain ⟨last,v,run,read,endpoint⟩ := (LinkKernel.check_model h axes value).mp checked
  rw [opened,weight.mle_eq read] at endpoint
  rw [← h.nv_eq] at run
  rw [test_iff_sum h m]
  by_cases good : LinkKernel.claim t = dot X (atWeight t axes x.1.1)
  · exact .inl good
  · exact .inr ⟨good,last,run,endpoint⟩

theorem check_to_test (h : Receipt nv ctx root air wire t) (m : Fixed t axes c x)
    (X : Matrix t) (checked : LinkKernel.check t axes value = true)
    (opened : scalar value = mle t X)
    (kernel : SignBits t x.1.1 → WeightExact t axes x.1.1)
    (sound : ¬ SumcheckMiss t X (atWeight t axes x.1.1)) :
    Test X c x :=
  (check_or_miss h m X checked opened (kernel m.signs)).resolve_right sound

theorem correct_target (m : Fixed t axes c x) (airReceipt : LinkAxis.Receipt t o axes)
    {X : Matrix t} (good : Correct X c x.1) :
    LinkAxis.mixedTarget t o =
      LinkLift.weighted X (LinkAxis.low t o) (LinkAxis.high t o) := by
  have target := good.reduce
  rw [m.moments,m.a,m.b,airReceipt.left,airReceipt.right,airReceipt.target] at target
  exact target

theorem checked_target_or_failure (h : Receipt nv ctx root air wire t)
    (airReceipt : LinkAxis.Receipt t o axes) (m : Fixed t axes c x)
    (X : Matrix t) (checked : LinkKernel.check t axes value = true)
    (opened : scalar value = mle t X)
    (kernel : SignBits t x.1.1 → WeightExact t axes x.1.1) :
    SumcheckMiss t X (atWeight t axes x.1.1) ∨
    (Test X c x ∧ Invalid X c x.1) ∨
    ((∀ i j, LinkSign.Small (4 * X i j)) ∧
      LinkAxis.mixedTarget t o = LinkLift.weighted X (LinkAxis.low t o) (LinkAxis.high t o)) := by
  rcases check_or_miss h m X checked opened (kernel m.signs) with pass | miss
  · by_cases good : Correct X c x.1
    · exact .inr (.inr ⟨good.1,correct_target m airReceipt good⟩)
    · exact .inr (.inl ⟨pass,(invalid_iff ..).mpr good⟩)
  · exact .inl miss

end Cryptix.CertiAkita.LinkCombined
