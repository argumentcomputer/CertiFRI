import CryptixProofs.CertiAkita.DirectFoldEvaluation
import CryptixProofs.CertiAkita.DirectProductJoint

/-!
# A single setup and two concrete headers

The record fixes both PCS requests through the byte reader. In
particular the first request is the result of the arithmetic
callback on this packet. The second request uses the entire first
endpoint. No new request is passed to the verifier.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

variable {front : Front} {b : Packet} {H : Hash} {r : Record}

structure Frame (front : Front) (b : Packet) (H : Hash) (r : Record) where
  parent : Header
  child : Second.Header
  table : Array F
  entered : start (pipeline front) b H = some parent
  joined : Sequential.middle (pipeline front) b H = some child
  bound : parent.x = b.x
  commitment : readImage? b.cm = some parent.cm
  derived : Direct.derive? front b.x b.cm b.arithmetic = some parent.q
  root : Valid parent.x parent.cm parent.q
  profile : child.a = b.x.profile
  previous : Sequential.first (pipeline front) b H = some child.previous
  previousLength : child.previous.point.length = Reduction.axes child.a
  setup : QuadSetup.derive? b.x.profile.capacity = some table
  leftImage : parent.next = r.left.header.next
  rightImage : child.next = r.right.header.next
  initial : ∃ req, choose front b H .first = some req ∧
    req.problem = .source parent r.firstValues table
  carried : ∃ req, choose front b H .second = some req ∧
    req.problem = .carried child r.secondValues table

theorem initial_request {h : Header} (ran : start (pipeline front) b H = some h) :
    h.x = b.x ∧ readImage? b.cm = some h.cm ∧
      Direct.derive? front b.x b.cm b.arithmetic = some h.q ∧ Valid h.x h.cm h.q := by
  obtain ⟨_,_,act⟩ := Option.bind_eq_some_iff.mp ran
  have en : Sequential.enter front b = some h := act
  obtain ⟨q,derived,g⟩ := Option.bind_eq_some_iff.mp en
  obtain ⟨cm,img,g⟩ := Option.bind_eq_some_iff.mp g
  obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp g
  obtain ⟨good,hx,hc,hq,_⟩ := Reduction.header_exact parsed
  rw [hx,hc,hq]
  exact ⟨rfl,img,derived,good⟩

theorem initial_frame {z : Ticket .first} {c : Claims} {out : Pending}
    (link : StageLink front b H z c out) :
    ∃ h s, start (pipeline front) b H = some h ∧ h.next = z.header.next ∧
      QuadSetup.derive? b.x.profile.capacity = some s ∧
      ∃ req, choose front b H .first = some req ∧ req.problem = .source h c s := by
  obtain ⟨req,hit,_,_,im,val,_⟩ := link
  obtain ⟨h,enter,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨cl,_,reqOk⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨s,sh,rest⟩ := Option.bind_eq_some_iff.mp reqOk
  obtain ⟨_,_,reqEq⟩ := Option.bind_eq_some_iff.mp rest
  obtain rfl := Option.some.inj reqEq
  change cl = c at val
  subst cl
  exact ⟨h,s,enter,im,sh,_,hit,rfl⟩

theorem carried_frame {z : Ticket .second} {c : Claims} {out : Pending}
    (link : StageLink front b H z c out) :
    ∃ h s, Sequential.middle (pipeline front) b H = some h ∧ h.next = z.header.next ∧
      QuadSetup.derive? b.x.profile.capacity = some s ∧
      ∃ req, choose front b H .second = some req ∧ req.problem = .carried h c s := by
  obtain ⟨req,hit,_,_,im,val,_⟩ := link
  obtain ⟨h,enter,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨cl,_,reqOk⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨s,sh,rest⟩ := Option.bind_eq_some_iff.mp reqOk
  obtain ⟨_,_,reqEq⟩ := Option.bind_eq_some_iff.mp rest
  obtain rfl := Option.some.inj reqEq
  change cl = c at val
  subst cl
  exact ⟨h,s,enter,im,sh,_,hit,rfl⟩

theorem frame (ok : Ran (pipeline front) b H r) : Nonempty (Frame front b H r) := by
  obtain ⟨_,_,lf,rt⟩ := chain ok
  obtain ⟨h,s,ent,left,der,l⟩ := initial_frame lf
  obtain ⟨k,t,mid,right,der',r'⟩ := carried_frame rt
  obtain rfl := Option.some.inj (der.symm.trans der')
  obtain ⟨hx,img,act,val⟩ := initial_request ent
  obtain ⟨p,ran,head⟩ := Option.bind_eq_some_iff.mp mid
  obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp head
  obtain ⟨len,ha,hp,_⟩ := Second.header_exact parsed
  exact ⟨⟨h,k,s,ent,mid,hx,img,act,val,ha,by rw [hp];exact ran,
    by rw [hp,ha];exact len,der,left,right,l,r'⟩⟩

end Cryptix.CertiAkita.Direct.Product.Fold
