import CryptixProofs.CertiAkita.QuadColumnLayout

/-!
# The executable quadratic axis decoder

The target check below reads the actual signed array. The shared
layout lemmas also take a transcript, though their geometry depends
only on the dimension, AIR and mixer. A zero array supplies their
unused moment argument. This keeps the conclusion independent of
any magnitude bound on the input to the axis decoder.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadColumn

open Cryptix.CertiFRI.P3 (Digest64 GoldilocksExt5)
open Cryptix.CertiWHIR (buildEqTable powersExt5)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Cryptix.CertiWHIR.Exec.Hop4AirSound (buildEqTable_refines)
open LinkAxis (Axes Domain view low high factors powers combine targets)
open QuadWire (Header)

private def data (t : Header) (ms : Array ℤ) : LinkWire.Transcript :=
  ⟨t.nv,t.nonce,t.reports,ms,t.seed,t.gold,t.state,0,0,0,#[],#[],t.state,t.seed⟩

private def layout (t : Header) := data t (LinkLift.flatten (fun _ _ => 0))

attribute [local irreducible] LinkLift.flatten

variable {t : Header} {o : OuterAirTransparentResult} {a : Axes}

private theorem geometry (selected : LinkAxis.nv? o.zWhir.size = some t.nv)
    (work : t.nonce < 16) (goldSize : t.gold.size = 5) (width : o.targets.size = 20) :
    Domain (layout t) o := by
  refine ⟨(LinkAxis.nv_iff ..).mp selected,work,goldSize,width,?_,?_⟩
  · simp only [layout,data,LinkLift.flatten_size]
  simp only [layout,data,LinkLift.unflatten_flatten]
  exact fun _ _ => Nat.zero_le _

private theorem factor_views {u : LinkWire.Transcript} (h : Domain u o)
    (eq : factors (u.nv/2) o.zWhir (powers u) = a) :
    view u a.a = low u o ∧ view u a.b = high u o := by
  subst a
  constructor
  · funext i
    have live : i.val < (buildEqTable (o.zWhir.extract 0 (u.nv/2))).size := by
      rw [LinkAxis.low_size h]
      exact i.isLt
    simp only [view,factors,← Array.getElem_eq_getD (h := live),(buildEqTable_refines _).2,low]
  · funext j
    simp only [view,factors,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
      dite_eq_left j.isLt,Option.getD_some]
    exact LinkAxis.high_eq u o j

private theorem held {c : Prop} [Decidable c] {u : Unit} (h : (guard c : Option Unit) = some u) :
    c := by
  by_cases ok : c
  · exact ok
  · simp [guard,ok] at h

attribute [local irreducible] LinkAxis.momentValue LinkAxis.fourTarget factors powersExt5

private theorem checked (selected : LinkAxis.nv? o.zWhir.size = some t.nv)
    (axes : QuadKernel.axes? t o = some a) :
    Domain (layout t) o ∧
    LinkLift.reduce (LinkLift.unflatten t.moments) =
      combine (targets o) (GoldilocksExt5.ofBasis t.gold).toModel ∧
    factors ((layout t).nv/2) o.zWhir (powers (layout t)) = a := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp axes
  obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,target,last⟩ := Option.bind_eq_some_iff.mp rest
  have sizes := held guarded
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at sizes
  obtain ⟨⟨⟨⟨width,goldSize⟩,work⟩,_⟩,_⟩ := sizes
  refine ⟨geometry selected work goldSize width,?_,Option.some.inj last⟩
  exact (LinkAxis.target_iff (data t t.moments) o).mp (held target)

attribute [local irreducible] LinkLift.reduce QuadDot.moments matrix combine values

theorem combine_eq (X : Source) (root : Digest64)
    (selected : LinkAxis.nv? o.zWhir.size = some t.nv)
    (axes : QuadKernel.axes? t o = some a)
    (correct : LinkLift.unflatten t.moments = QuadDot.moments (matrix X root t.nv) a) :
    combine (targets o) (GoldilocksExt5.ofBasis t.gold).toModel =
      combine (values X root t.nv o) (GoldilocksExt5.ofBasis t.gold).toModel := by
  obtain ⟨h,target,eq⟩ := checked selected axes
  obtain ⟨left,right⟩ := factor_views h eq
  rw [← target,correct]
  have reduced := reduce_columns X root (t := layout t) (o := o) (a := a) h left right
  simpa only [LinkAxis.mixer,layout,data] using reduced

end Cryptix.CertiAkita.QuadColumn
