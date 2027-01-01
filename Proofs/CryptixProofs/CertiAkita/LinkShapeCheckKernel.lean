import CryptixProofs.CertiAkita.LinkGameReceipt
import CryptixProofs.CertiAkita.LinkWeightShape
import CryptixProofs.CertiAkita.LinkCube

/-!
# Linked quadratic replay with an ideal digest oracle

Only the ordered read results are needed to recover the public input
claim, the degree-two history and its final equation. The transcript
need not be an output of the concrete hash implementation.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkShapeCheck

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Fp128 (F)
open Fp128.Ext (scalar)
open LinkWire (Transcript)
open LinkCombined (Matrix sampleSigns atWeight)

variable {coins : LinkGame.Fields} {H : LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Digest64}
  {t : Transcript} {last value : F}

private theorem mapped_array {A : Type} {n : ℕ} {f : ℕ → Option A} {xs : Array A}
    (h : (List.range n).mapM f = some xs.toList) : LinkWire.Reads n f xs := by
  have read := LinkWire.mapped h
  rwa [Array.toArray_toList] at read

theorem selected (h : LinkGame.Receipt H nv ctx root air wire t coins) :
    t.nv = 30 ∨ t.nv = 32 := by
  rw [h.nv_eq]
  exact h.selected

theorem point_size (h : LinkGame.Receipt H nv ctx root air wire t coins) :
    t.point.size = t.nv :=
  h.rounds.point.trans h.nv_eq.symm

theorem moments_bounded (h : LinkGame.Receipt H nv ctx root air wire t coins) :
    LinkLift.Bounded (LinkLift.unflatten t.moments) :=
  LinkWire.bounded_moments (mapped_array h.moments)

theorem report_bound (h : LinkGame.Receipt H nv ctx root air wire t coins) (i : Fin 704) :
    (LinkKernel.reports t i).natAbs ≤ 2^83 := by
  have reports := mapped_array h.reports
  have live : i.val < t.reports.size := i.isLt.trans_eq reports.size.symm
  rw [LinkKernel.reports,← Array.getElem_eq_getD (h := live)]
  exact (LinkWire.report_read (reports.at_index i.val i.isLt)).1

theorem initial_receipt (h : LinkGame.Receipt H nv ctx root air wire t coins) :
    scalar (LinkKernel.initial t) = LinkKernel.claim t :=
  LinkKernel.initial_eq t (mapped_array h.reports).size (mapped_array h.moments).size

theorem final_iff (h : LinkGame.Receipt H nv ctx root air wire t coins) :
    LinkKernel.final? t = some last ↔ LinkKernel.Replay nv t last := by
  rw [LinkKernel.final?,h.nv_eq,BookSum.replay_iff]
  constructor
  · exact fun ok => ⟨_,initial_receipt h,ok⟩
  · rintro ⟨start,eq,ok⟩
    have same := BookSum.scalar_injective (eq.trans (initial_receipt h).symm)
    exact same ▸ ok

theorem check_model (h : LinkGame.Receipt H nv ctx root air wire t coins)
    (a : LinkAxis.Axes) (v : F) :
    LinkKernel.check t a v = true ↔
      ∃ y weight, LinkKernel.Replay nv t y ∧ LinkKernel.weight? t a = some weight ∧
        scalar y = scalar v * scalar weight := by
  simp only [LinkKernel.check_iff,final_iff h,← BookSum.scalar_mul,BookSum.scalar_injective.eq_iff]

variable {o : OuterAirTransparentResult} {a : LinkAxis.Axes}

/-- On an authenticated opening the accepted final scalar is the
product at the packet point with the actual public sign table. -/
theorem endpoint (h : LinkGame.Receipt H nv ctx root air wire t coins)
    (axes : LinkAxis.Receipt t o a) (checked : LinkKernel.check t a value = true)
    (X : Matrix t) (opened : scalar value = LinkCombined.mle t X) :
    ∃ y, LinkKernel.Replay t.nv t y ∧
      scalar y = LinkCombined.mle t X * LinkCombined.mle t (atWeight t a (sampleSigns t)) := by
  obtain ⟨y,weight,run,read,eq⟩ := (check_model h a value).mp checked
  have exactWeight := LinkCombined.weight_shape t (selected h) (point_size h) axes
  rw [opened,exactWeight.mle_eq read] at eq
  rw [← h.nv_eq] at run
  exact ⟨y,run,eq⟩

end Cryptix.CertiAkita.LinkShapeCheck
