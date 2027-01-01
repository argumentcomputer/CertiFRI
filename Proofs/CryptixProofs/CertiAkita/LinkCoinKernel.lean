import CryptixProofs.CertiAkita.LinkCoinSignTest
import CryptixProofs.CertiAkita.LinkWeightShape

/-!
# The linked endpoint with an explicit sign stream

On the concrete BLAKE2b stream, the field equation is equivalent to
the executable check. The AIR receipt provides the axis dimensions.
The transcript hypotheses ensure the point covers both half tables.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Fp128 (F)
open Fp128.Ext (scalar)
open LinkWire (Transcript)
open LinkAxis (Axes)
open LinkCombined (atWeight)

def check (S : Digest64 → SignRow) (t : Transcript) (a : Axes) (v : F) : Prop :=
  ∃ y, LinkKernel.final? t = some y ∧
    scalar y = scalar v * LinkCombined.mle t (atWeight t a (probes S t))

attribute [local irreducible] LinkKernel.marginal BookScan.eqs LinkKernel.weighted
  LinkKernel.byteValues

theorem weight_exists (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32)
    (size : t.point.size = t.nv) {o : OuterAirTransparentResult} {a : Axes}
    (h : LinkAxis.Receipt t o a) : ∃ w, LinkKernel.weight? t a = some w := by
  let k := t.nv / 2
  let table := LinkKernel.byteValues t.r
  let lo := LinkKernel.marginal t.seed 0 table (BookScan.eqs (t.point.extract 0 k)) a.a
  let hi := LinkKernel.marginal t.seed 1 table (BookScan.eqs (t.point.extract k t.nv)) a.b
  refine ⟨LinkKernel.weighted t.s t.w lo hi,?_⟩
  unfold LinkKernel.weight?
  refine Option.bind_eq_some_iff.mpr ⟨(),?_,?_⟩
  · simp [guard,size,sel]
  refine Option.bind_eq_some_iff.mpr ⟨(),?_,rfl⟩
  simp [guard,h.aSize,h.bSize]

attribute [local irreducible] LinkKernel.weight? LinkKernel.final? LinkCombined.mle atWeight probes
  LinkCombined.sampleSigns

theorem check_blake (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32)
    (size : t.point.size = t.nv) (a : Axes) (v : F) {o : OuterAirTransparentResult}
    (axes : LinkAxis.axes? t o = some a) :
    check (signStream.view LinkDigest.blake) t a v ↔ LinkKernel.check t a v = true := by
  have verified := LinkAxis.axes_receipt axes
  have exactWeight := LinkCombined.weight_shape t sel size verified
  rw [check,probes_blake t sel,LinkKernel.check_iff]
  constructor
  · rintro ⟨y,run,equation⟩
    obtain ⟨w,read⟩ := weight_exists t sel size verified
    refine ⟨y,w,run,read,BookSum.scalar_injective ?_⟩
    rw [BookSum.scalar_mul,exactWeight.mle_eq read]
    exact equation
  · rintro ⟨y,w,run,read,eq⟩
    refine ⟨y,run,?_⟩
    rw [eq,BookSum.scalar_mul,exactWeight.mle_eq read]

end Cryptix.CertiAkita.LinkCoin
