import CryptixProofs.CertiAkita.QuadPathHistory
import CryptixProofs.CertiAkita.QuadHeaderRecover
import CryptixProofs.CertiAkita.QuadColumnData
import CryptixProofs.CertiAkita.QuadCube
import CryptixProofs.CertiAkita.QuadWeight

/-!
# Comparison at the recorded binding digest

The matrix is fixed for each root before the experiment. The public
factor uses the seed, reports, post draws, AIR and signs. All draws
needed for that factor are outside the per-round chain, including
the other three indices of the same personalized draw domain.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (toDigest Space)
open LinkPath (Hash)
open LinkCoin (fill goldStream)
open QuadHeader (Receipt)
open QuadWire (Header)
open QuadColumn (Source matrix)
open Qrom.Restriction (Extra splice_off)

abbrev Side := Extra place → Digest64

def outside (H : Hash) : Side := fun z => H z.1

def fixed (H : Hash) : Hash := fill place (outside H)

theorem fixed_gold (H : Hash) : (channel (fixed H)).gold = (channel H).gold := by
  have g : goldStream.view (fixed H) = goldStream.view H :=
    LinkCoin.view_fixed place H goldStream off_gold
  simp only [channel_gold,LinkCoin.fields,g]

theorem fixed_signs (H : Hash) : (channel (fixed H)).signs = (channel H).signs := by
  change signFrom (fixed H) = signFrom H
  funext seed side i
  unfold signFrom
  split
  · apply congrArg LinkCoin.signBuffer
    funext b
    exact splice_off place (fun _ => Digest64.zero) (outside H) _ (off_sign _ _)
  · rfl

theorem fixed_post (H : Hash) (d : Digest64) : postView (fixed H) d = postView H d :=
  funext fun i => splice_off place (fun _ => Digest64.zero) (outside H) _ (off_post d i)

theorem fixed_kernel (H : Hash) (h : Header) (a : LinkAxis.Axes) :
    QuadWeight.kernel (channel (fixed H)) h a = QuadWeight.kernel (channel H) h a := by
  funext i j
  simp only [QuadWeight.kernel,QuadWeight.flag,fixed_signs]

def target (X : Source) (root : P3.Digest64) (H : Hash) (h : Header)
    (a : LinkAxis.Axes) : QuadRound.Target :=
  ⟨h.nv,QuadWire.initial h,QuadCube.product h.nv
    (QuadDot.embedded (matrix X root h.nv)) (QuadWeight.kernel (channel H) h a)⟩

def policy (X : Source) (A : WhirHashOracle) (x : WideAir.Public) (G : Side) : Policy :=
  fun s b d => do
    let H := fill place G
    let o ← LinkCoin.air? A x s
    let n ← LinkAxis.nv? o.zWhir.size
    let h ← QuadHeader.parse? n s b d (channel H).gold (postView H d)
    let a ← QuadKernel.axes? h o
    return target X (toP3Digest s.root) H h a

variable {A : WhirHashOracle} {x : WideAir.Public} {H : Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {o : OuterAirTransparentResult} {h : Header} {a : LinkAxis.Axes}

theorem root_eq (ok : Receipt H nv ctx o.root0 air wire h) :
    toP3Digest ok.startKey.root = o.root0 := toP3Digest_ofP3Digest _

attribute [local irreducible] LinkCoin.air? QuadHeader.parse? QuadKernel.axes?
  LinkAxis.nv? QuadWeight.kernel QuadWire.initial QuadCube.product

theorem policy_eq (X : Source) (ok : Receipt H nv ctx o.root0 air wire h)
    (airEq : LinkCoin.air? A x ok.startKey = some o)
    (dim : LinkAxis.nv? o.zWhir.size = some nv) (axes : QuadKernel.axes? h o = some a) :
    policy X A x (outside H) ok.startKey ok.bindKey (toDigest h.state) =
      some (target X o.root0 H h a) := by
  have hdr : QuadHeader.parse? nv ok.startKey ok.bindKey (toDigest h.state)
      (channel (fixed H)).gold (postView (fixed H) (toDigest h.state)) = some h := by
    rw [fixed_gold,fixed_post]
    exact QuadHeader.parsed ok
  refine Option.bind_eq_some_iff.mpr ⟨o,airEq,Option.bind_eq_some_iff.mpr ⟨nv,dim,
    Option.bind_eq_some_iff.mpr ⟨h,hdr,Option.bind_eq_some_iff.mpr ⟨a,axes,?_⟩⟩⟩⟩
  change some (target X (toP3Digest ok.startKey.root) (fixed H) h a) = _
  rw [root_eq ok,target,fixed_kernel]
  rfl

end Cryptix.CertiAkita.QuadPath
