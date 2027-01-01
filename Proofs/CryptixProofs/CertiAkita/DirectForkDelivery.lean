import CryptixProofs.CertiAkita.DirectForkPaired
import CryptixProofs.CertiAkita.DirectForkAdaptive

/-!
# Delivery of a bounded predecessor on a retained family

Use the measured seed for each anchor. Retain the endpoint of the
anchor itself and allow different energies, third commitments and
product messages on each neighboring response. No event here
mentions the truth of the original application.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)
open Direct.Tail (Header blocks imageTerms laneValues tape seedFrom)
open Direct.Tail.Rows (pathF pathH decodedT decodedE rawZ)
open Reduction.Projection (eqTable)
open Product.Fold (signedAction responseImage responseImage_base imageConvolution_base)
open TraceLine (Claim Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Direct.Tail.Replay (Route Before Done Explained)
open Direct.Tail.Sign (Prior)
open Qrom (Prover probability xor)
open scoped Classical
open Direct.Tail (seedMessage seedAddress parsed_seed_room header_exact header?)
open Direct.Tail.Rows (path_compare pathH_compare path_capacity loaded_bound PathDisagreement)
open ExtractRegistry (Bounded)

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (read : W → Array F)

def Delivered : SelectedEvent W x.profile := fun d H w zs =>
  ∃ h q v, Issued r x s w H h q ∧
    run x.profile read d H w zs = some v ∧
    Prior x.profile s v h.prev ∧ TraceLine.Correct v h.prev ∧
    Explained h s H q (read w)

def Conflict : SelectedEvent W x.profile := fun d H w zs =>
  ∃ i : Index x.profile, ∃ h k, Observed r x s read w H h ∧
    Observed r x s read (zs i).2 (replace H d i (zs i).1) k ∧
    (collision H h k ∨ Changed x.profile s (read w) (read (zs i).2))

def Rejected (a : Profile) (u : W → Array F) : SelectedEvent W a := fun d H w zs =>
  normal a (u w) ≠ true ∨ run a u d H w zs = none

def Compatible : SelectedEvent W x.profile := fun d H w zs =>
  (∃ h, Observed r x s read w H h) ∧
  (∀ i, ∃ k, Observed r x s read (zs i).2 (replace H d i (zs i).1) k) ∧
  ¬Conflict r x s read d H w zs ∧ ¬Rejected x.profile read d H w zs

variable {H : Hash} {d : Digest64} {w : W} {zs : Replies W x.profile}

theorem deliver (pin : QuadSetup.Receipt x.profile.capacity s)
    (ok : Supported x.profile d (Accepted r x s) H w zs)
    (key : Matching x.profile (Direct.Tail.Sign.atSeed r) d H w zs)
    (yes : Compatible r x s read d H w zs) :
    Delivered r x s read d H w zs := by
  obtain ⟨⟨h,base⟩,neighbors,none,reject⟩ := yes
  have clean := not_or.mp reject
  have canon := not_not.mp clean.1
  have family : Family x.profile s h.prev (read w)
      (physical x.profile d H (read w)) (others d H read zs) := by
    refine ⟨ok.neighbors read,base.at_draw key.1,?_⟩
    intro i
    obtain ⟨k,fresh⟩ := neighbors i
    exact (base.neighbor i _ fresh key.1 (key.2 i) pin.size).resolve_right
      (fun fail => none ⟨i,h,k,base,fresh,fail⟩)
  have produced : ∃ v, run x.profile read d H w zs = some v := by
    cases eq : run x.profile read d H w zs with
    | some v => exact ⟨v,rfl⟩
    | none => exact False.elim (clean.2 eq)
  obtain ⟨v,runOK⟩ := produced
  have prior := third_sound (v:=v) (base.boundary canon) family
    ((run_eq x.profile read d H w zs).symm.trans runOK)
  obtain ⟨q,packet,expl⟩ := base
  exact ⟨h,q,v,packet,runOK,prior.1,prior.2,expl⟩

theorem reject_exact (ok : Supported x.profile d (Accepted r x s) H w zs) :
    Rejected x.profile read d H w zs ↔
      normal x.profile (read w) ≠ true ∨
      ∃ t, collect? (physical x.profile d H (read w)) (others d H read zs) = some t ∧
        let z := flatten (width x.profile) 256 (Second.active x.profile) t
        (¬Bounded 8 z ∨ t ≠ row z) :=
  or_congr Iff.rfl (ok.reject read)

end Cryptix.CertiAkita.Direct.Fork.Tail
