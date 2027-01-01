import Cryptix.CertiAkita.LinkCheck
import CryptixProofs.CertiAkita.BookComplete

/-!
# Linked opening replay from its exact point and session

The cross-field transcript supplies both the point and the session
identifier. The initial claim and the first duplex absorb use the same
point. The commitment digest includes the selected catalog entry and
all sixteen field elements. All transitions consume the canonically
decoded messages in the order of the public schedule.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCheck

open Cryptix.CertiFRI.P3 (Digest64)
open WideAir (Frame)
open BookWire (Profile)
open Fp128 (F le)

def commitment (catalog : ByteArray) (group : Array F) : ByteArray :=
  let canonical := catalog.extract 68 283 ++ Book.encode group
  let tag := "akita-pcs/commitment-digest/v8".toUTF8 ++ le 2 0
  Sha3.sha3_256 (tag ++ canonical)

def initial (p : Profile) (f : Frame) (point : Array F) (session : Digest64)
    (catalog : ByteArray) : BookSponge.State :=
  BookSponge.absorb (BookSponge.init session.toBytes)
    (Book.protocol p ++ commitment catalog f.group ++ Book.encode point ++ le 16 f.value.val)

attribute [local irreducible] BookSponge.init BookSponge.absorb Book.protocol
  Book.encode WideAir.profile? BookWire.parse Book.loop? Book.terminal?

theorem digest_iff (p : Profile) (group : Array F) (digest : ByteArray) :
    Book.groupDigest? p group = some digest ↔
      group.size = 16 ∧ ∃ catalog, WideAir.profile? p.nv = some catalog ∧
        commitment catalog group = digest := by
  constructor
  · intro h
    obtain ⟨catalog,key,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨size,done⟩ := Book.frame_guard rest
    exact ⟨beq_iff_eq.mp size,catalog,key,Option.some.inj done⟩
  · rintro ⟨size,catalog,key,rfl⟩
    refine Option.bind_eq_some_iff.mpr ⟨catalog,key,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,size],rfl⟩

attribute [local irreducible] Book.groupDigest?

theorem startAt_iff (p : Profile) (f : Frame) (point : Array F) (session : Digest64)
    (s : BookSponge.State) :
    Book.startAt? p f point session = some s ↔
      f.nv = p.nv ∧ point.size = f.nv ∧ f.group.size = 16 ∧
      ∃ catalog, WideAir.profile? p.nv = some catalog ∧
        initial p f point session catalog = s := by
  constructor
  · intro h
    unfold Book.startAt? at h
    obtain ⟨allowed,rest⟩ := Book.frame_guard h
    rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at allowed
    obtain ⟨digest,hd,done⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨len,catalog,pin,rfl⟩ := (digest_iff ..).mp hd
    exact ⟨allowed.1,allowed.2.trans allowed.1.symm,len,catalog,pin,Option.some.inj done⟩
  · rintro ⟨nv,width,len,catalog,pin,rfl⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,width,nv],?_⟩
    exact Option.bind_eq_some_iff.mpr
      ⟨commitment catalog f.group,(digest_iff ..).mpr ⟨len,catalog,pin,rfl⟩,rfl⟩

attribute [local irreducible] Book.startAt?

structure Start (f : Frame) (point : Array F) (session : Digest64)
    (o : Book.Obligations) (x : Book.Carry) : Prop where
  width : point.size = f.nv
  count : f.group.size = 16
  claim : x.input = ⟨f.group,point,f.value⟩
  frames : x.cursor.frames = o.frame.messages.toList
  state : ∃ catalog, WideAir.profile? o.profile.nv = some catalog ∧
    initial o.profile f point session catalog = x.cursor.state

structure Full (f : Frame) (point : Array F) (session : Digest64)
    (o : Book.Obligations) : Prop where
  wire : BookTerminal.Wire f o
  order : o.equations.map Book.Equation.index = List.range (Book.formats o.profile).size
  start : ∃ x y, Start f point session o x ∧
    Book.History o.profile (List.range (Book.formats o.profile).size) x o.equations y ∧
    Book.Finish o y

variable {f : Frame} {point : Array F} {session : Digest64} {o : Book.Obligations}

theorem full (ok : replayAt? f point session = some o) : Full f point session o := by
  obtain ⟨p,profile,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,init,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨frame,parsed,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨es,y⟩,run,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e,last,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,term,done⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj done
  obtain ⟨_,width,count,state⟩ := (startAt_iff ..).mp init
  obtain ⟨read,source,digest,carry⟩ := BookTerminal.terminal_data term
  have spec := BookWire.terminal_spec parsed read
  have path := Book.history run
  let x : Book.Carry := ⟨⟨f.group,point,f.value⟩,⟨s,frame.messages.toList⟩⟩
  refine ⟨?_,path.order,x,y,⟨width,count,rfl,rfl,state⟩,path,
    e,last,term,source.trans (path.last last)⟩
  exact ⟨(Profile.ofNv?_iff ..).mp profile,BookWire.parse_valid parsed,spec,carry,
    ⟨e,last,digest⟩,(Rice.decode_valid spec.rice).norm⟩

private theorem root_step {p : Profile} {x y : Book.Carry} {is : List Nat}
    {es : List Book.Equation} (h : Book.History p is x es y) (head : is.head? = some 0) :
    ∃ e rest z, es = e :: rest ∧ Book.Transition p 0 x e z := by
  cases h with
  | nil => contradiction
  | cons step _ =>
    obtain rfl := Option.some.inj head
    exact ⟨_,_,_,rfl,step⟩

/-- The root range proof starts with the link session, before any
recursive claim is fed to the duplex. -/
theorem Full.first (h : Full f point session o) :
    ∃ catalog e es, WideAir.profile? o.profile.nv = some catalog ∧
      o.equations = e :: es ∧ e.index = 0 ∧
      e.input = ⟨f.group,point,f.value⟩ ∧
      Book.FirstReceipt o.profile 0
        ⟨initial o.profile f point session catalog,o.frame.messages.toList⟩ e.stage := by
  obtain ⟨x,y,start,path,_⟩ := h.start
  have head : (List.range (Book.formats o.profile).size).head? = some 0 := by
    cases o.profile <;> rfl
  obtain ⟨e,es,z,esEq,step⟩ := root_step path head
  obtain ⟨catalog,pin,state⟩ := start.state
  refine ⟨catalog,e,es,pin,esEq,step.index,step.source.trans start.claim,?_⟩
  rw [state,← start.frames]
  exact step.range

end Cryptix.CertiAkita.LinkCheck
