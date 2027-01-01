import Cryptix.CertiAkita.QuadCheck
import CryptixProofs.CertiAkita.QuadPathPolicy

/-!
# Public request and residual opening

The measured packet contains an untrusted value. A successful
reduction fixes the root, opening point, session and scalar. Equality
to the source polynomial at that point is an explicit obligation.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadGame

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest_ofP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open QuadCheck (Packet prepareWith reduceWith)
open QuadKernel (Checked)
open QuadPath (channel)
open QuadColumn (Source matrix)
open LinkPath (Hash)
open WideAir (Public)
open QuadField (model)

def pick (A : WhirHashOracle) (x : Public) (b : Packet) : QuadPath.Input :=
  match prepareWith A x b with
  | some o => QuadPath.select b.ctx o.root0 b.air b.quad
  | none => QuadPath.fallback

structure Run (A : WhirHashOracle) (x : Public) (b : Packet) (H : Hash)
    (o : OuterAirTransparentResult) (c : Checked) (a : LinkAxis.Axes) : Prop where
  value : b.value = QuadField.encode c.request.value
  prepared : prepareWith A x b = some o
  dim : LinkAxis.nv? o.zWhir.size = some c.header.nv
  header : QuadHeader.Receipt H c.header.nv b.ctx o.root0 b.air b.quad c.header
  rounds : QuadWire.rounds? (channel H) c.header b.quad = some c.endState
  axes : QuadKernel.axes? c.header o = some a
  factor : QuadKernel.factor? (channel H) c.header a c.endState.point = some c.factor
  point : c.request.point = c.endState.point
  session : c.request.session = (channel H).session o.root0 c.endState.state
  endEq : c.endState.claim = c.request.value * c.factor

variable {A : WhirHashOracle} {x : Public} {b : Packet} {H : Hash}
    {o : OuterAirTransparentResult} {c : Checked} {a : LinkAxis.Axes}

attribute [local irreducible] QuadWire.header? QuadWire.rounds? QuadKernel.axes?
  QuadKernel.factor? channel LinkAxis.nv? prepareWith

theorem run (ok : reduceWith A (channel H) x b = some (o,c)) :
    ∃ a, Run A x b H o c a := by
  obtain ⟨v,value,prepared,red⟩ := (QuadCheck.reduce_iff ..).mp ok
  obtain ⟨nv,dim,rest⟩ := Option.bind_eq_some_iff.mp red
  obtain ⟨t,read,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨u,rounds,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨axes,draw,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨w,factor,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,guarded,last⟩ := Option.bind_eq_some_iff.mp rest
  have endpoint : u.claim = v*w := by
    unfold guard at guarded
    split at guarded
    · assumption
    · contradiction
  have hdr := QuadHeader.receipt read
  have eq := hdr.nv_eq
  subst nv
  obtain rfl := Option.some.inj last
  exact ⟨axes,value,prepared,dim,hdr,rounds,draw,factor,rfl,rfl,endpoint⟩

theorem Run.chosen (r : Run A x b H o c a) :
    pick A x b = QuadPath.chosen r.header := by
  rw [pick,r.prepared]
  exact QuadPath.select_eq r.header

theorem Run.air (r : Run A x b H o c a) :
    LinkCoin.air? A x r.header.startKey = some o := by
  have p := r.prepared
  unfold prepareWith at p
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨root,_,replay⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,_,eq,_,_⟩ := (WideAir.request_iff ..).mp replay
  rw [LinkCoin.air?,QuadPath.root_eq r.header]
  rw [← eq] at replay
  exact replay

def Matches (X : Source) (o : OuterAirTransparentResult) (c : Checked) : Prop :=
  model c.request.value = QuadCube.evaluate c.header.nv
    (QuadDot.embedded (matrix X o.root0 c.header.nv)) (c.request.point.toList.map model)

def Initial (X : Source) (H : Hash) (o : OuterAirTransparentResult) (c : Checked)
    (a : LinkAxis.Axes) : Prop :=
  model (QuadWire.initial c.header) =
    QuadCube.dot c.header.nv (QuadDot.embedded (matrix X o.root0 c.header.nv))
      (QuadWeight.kernel (channel H) c.header a)

theorem Run.final {X : Source} (r : Run A x b H o c a) (opening : Matches X o c) :
    model c.endState.claim =
      (QuadPath.target X o.root0 H c.header a).table (c.endState.point.toList.map model) := by
  unfold Matches at opening
  rw [r.point] at opening
  rw [r.endEq,QuadField.model_mul,opening,QuadWeight.weight_exact _ _ _ _ _ r.factor]
  rfl

end Cryptix.CertiAkita.QuadGame
