import CryptixProofs.CertiAkita.QuadPostFaultRate

/-!
# From an accepted true dot product to the charged post-report event

The pre-draw reconstruction erases only the binding digest and the
three draw values. The equality of the initial claim and the complete
public matrix product is an explicit premise. The result is a mark on
the row selected by the binding digest in the same ambient oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadFault

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (Seed Space toDigest)
open LinkPath (Hash)
open QuadPath (channel postPlace postPrior postView PostSide)
open QuadWire (Channel Header)
open QuadField (K L model)
open LinkAxis (Axes)
open LinkLift (Diagonals unflatten evalAt)


open QuadHeader (Receipt erase)
open LinkCoin (fill)

theorem reports_fixed (H : Hash) (t : Header) (M : QuadDot.Base t.nv) :
    QuadDot.reports (channel (fill postPlace (postPrior H))) (erase t) M =
      QuadDot.reports (channel H) t M := by
  have flags : QuadSign.flags (channel (fill postPlace (postPrior H))) t.seed t.nv =
      QuadSign.flags (channel H) t.seed t.nv := by
    funext k
    apply Prod.ext
    · funext i
      simp only [QuadSign.flags,QuadWeight.flag,QuadPath.post_sign_fixed]
    · funext j
      simp only [QuadSign.flags,QuadWeight.flag,QuadPath.post_sign_fixed]
  exact congrArg (QuadSign.actual M) flags

variable {A : WhirHashOracle} {x : WideAir.Public} {H : Hash} {nv : ℕ}
    {ctx air wire : ByteArray} {o : OuterAirTransparentResult} {t : Header} {a : Axes}

attribute [local irreducible] LinkCoin.air? LinkAxis.nv? QuadHeader.before? QuadKernel.axes?
  QuadDot.moments QuadDot.reports QuadPath.channel QuadCube.dot QuadWeight.kernel

theorem chosen_case (X : Source) (h : Receipt H nv ctx o.root0 air wire t)
    (airEq : LinkCoin.air? A x h.startKey = some o)
    (dim : LinkAxis.nv? o.zWhir.size = some nv) (axes : QuadKernel.axes? t o = some a) :
    chooseCase X A x (postPrior H) h.startKey h.bindKey =
      some ⟨erase t,QuadDot.moments (matrix X o.root0 t) a,
        QuadDot.reports (channel H) t (matrix X o.root0 t)⟩ := by
  have ax : QuadKernel.axes? (erase t) o = some a := by
    unfold QuadKernel.axes? at axes ⊢
    exact axes
  simp only [chooseCase,airEq,dim,QuadHeader.before_fixed h,ax,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  have hits := reports_fixed H t (matrix X o.root0 t)
  rw [← hits]
  rfl

theorem post_bad (X : Source) (h : Receipt H nv ctx o.root0 air wire t)
    (airEq : LinkCoin.air? A x h.startKey = some o)
    (dim : LinkAxis.nv? o.zWhir.size = some nv) (axes : QuadKernel.axes? t o = some a)
    (equal : model (QuadWire.initial t) =
      QuadCube.dot t.nv (QuadDot.embedded (matrix X o.root0 t))
        (QuadWeight.kernel (channel H) t a))
    (bad : (LinkLift.Bounded (QuadDot.moments (matrix X o.root0 t) a) ∧
        unflatten t.moments ≠ QuadDot.moments (matrix X o.root0 t) a) ∨
      ∃ i, (QuadHeader.reports t i : K) ≠ QuadDot.reports (channel H) t (matrix X o.root0 t) i) :
    PostBad X A x (postPrior H) h.startKey h.bindKey (postView H (toDigest t.state)) := by
  refine ⟨_,chosen_case X h airEq dim axes,?_,?_⟩
  · exact bad
  · refine ⟨t.r,t.s,t.w,h.post,?_⟩
    exact h.checked.initial.symm.trans
      (equal.trans (QuadDot.dot_scaled (channel H) t a (matrix X o.root0 t)))

end Cryptix.CertiAkita.QuadFault
