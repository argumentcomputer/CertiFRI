import CryptixProofs.CertiAkita.DirectRangeExact
import Cryptix.CertiAkita.DirectSecond

/-!
# The four range layouts of the direct byte verifier

A26 and A27 share one geometry. There are two different 28-variable
cases, distinguished by the first framed domain. Each geometry has
a fixed lane layout derived from the corresponding committed vector.
-/

namespace Cryptix.CertiAkita.Direct.DigitCheck

open QuadProduct (encodeRow encodeRow_size)
open Reduction (RangeContext)

inductive Edge where
  | first | second
  deriving DecidableEq

def Edge.tag : Edge → ByteArray
  | .first => Reduction.domain
  | .second => "IX.Akita.Dir1602".toUTF8

theorem Edge.length_tag (e : Edge) : e.tag.size = 16 := by cases e <;> rfl

theorem Edge.unique {e f : Edge} (h : e.tag = f.tag) : e = f := by
  cases e <;> cases f <;> first | rfl | exact False.elim ((by decide +kernel : _ ≠ _) h)

structure Shape where
  edge : Edge
  wide : Bool
  deriving DecidableEq

def shape (e : Edge) (a : Profile) : Shape := ⟨e,decide (a = .c30)⟩

namespace Shape

def nv (s : Shape) :=
  match s.edge with
  | .first => if s.wide then 30 else 28
  | .second => if s.wide then 28 else 27

def n (s : Shape) :=
  match s.edge with
  | .first => if s.wide then 26 else 25
  | .second => if s.wide then 23 else 22

def rows (s : Shape) :=
  match s.edge with
  | .first => 36864 * (if s.wide then 1024 else 512)
  | .second => (5*1024*1024 + 32*1536*(if s.wide then 256 else 128))/4

def active (s : Shape) := 4*s.rows+73728

def request (s : Shape) :=
  match s.edge with
  | .first => 360+32*(s.nv+1)
  | .second => 256+32*s.nv+32+64

theorem fits (s : Shape) :
    s.rows+73728 ≤ 2^s.n ∧ s.active ≤ 2^(s.n+2) ∧ 0 < s.n ∧ s.n ≤ 26 ∧
    s.nv ≤ 30 ∧ s.request ≤ 1352 ∧ Reduction.sumSize s.n ≤ 10520 := by
  obtain ⟨e,b⟩ := s
  cases e <;> cases b <;> decide +kernel

theorem determined {s t : Shape} (edge : s.edge = t.edge) (nv : s.nv = t.nv) : s = t := by
  obtain ⟨e,b⟩ := s
  obtain ⟨f,c⟩ := t
  change e = f at edge
  subst f
  cases e <;> cases b <;> cases c <;> first | rfl | contradiction

end Shape

def Ready (s : Shape) (h : RangeContext) :=
  h.n = s.n ∧ h.nv = s.nv ∧ h.nonces.size = 4*s.n ∧
  ∃ cm q op : ByteArray, h.prior = [s.edge.tag,cm,q,op] ∧
    cm.size = 256 ∧ q.size = s.request ∧ op.size = 256

theorem prior_length {s : Shape} {h : RangeContext} (ok : Ready s h) :
    h.prior.length = 4 := by
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := ok
  rw [eq];rfl

theorem header_size {s : Shape} {h : RangeContext} (ok : Ready s h) :
    h.bytes.size = 264 + 4*s.n := by
  rw [RangeContext.bytes,ByteArray.size_append,ByteArray.size_append,ok.2.2.1,encodeRow_size]
  rfl

theorem first_shape (a : Profile) :
    let s := shape .first a
    s.n = Reduction.dimension a ∧ s.nv = a.nv ∧ s.request = size a ∧
      s.rows = 36864*a.width ∧ s.n+2 = Reduction.axes a := by
  cases a <;> decide +kernel

theorem second_shape (a : Profile) :
    let s := shape .second a
    s.n = Second.variables a ∧ s.nv = Reduction.axes a ∧
    s.request = 256+32*Reduction.axes a+32+64 ∧
    s.active = Second.active a ∧ s.rows = Second.mainCount a / 4 := by
  cases a <;> decide +kernel

theorem first_ready {x : Input} {f : Image} {q : OpeningRequestV1} {op raw : ByteArray}
    {h : Reduction.Header} (parsed : Reduction.header? x f q op raw = some h) :
    Ready (shape .first x.profile) h.rangeContext := by
  obtain ⟨valid,hx,hf,hq,_,eq,sz⟩ := Reduction.header_exact parsed
  obtain ⟨n,nv,req,_⟩ := first_shape x.profile
  have len := congrArg ByteArray.size eq
  rw [Reduction.Header.bytes,ByteArray.size_append,ByteArray.size_append,
    encodeRow_size,sz,Reduction.headerBytes,show Reduction.version.size = 8 by rfl] at len
  refine ⟨?_,?_,?_,encodeRow h.cm,h.q.bytes h.x,encodeRow h.opening,rfl,
    encodeRow_size _,?_,encodeRow_size _⟩
  · exact (congrArg Reduction.dimension (congrArg Input.profile hx)).trans n.symm
  · exact (congrArg Profile.nv (congrArg Input.profile hx)).trans nv.symm
  · change h.nonces.size = _
    omega
  · rw [hx,hq,req]
    exact request_size valid.2.2

theorem second_ready {a : Profile} {p : Reduction.Pending} {op raw : ByteArray}
    {h : Second.Header} (parsed : Second.header? a p op raw = some h) :
    Ready (shape .second a) h.rangeContext := by
  obtain ⟨_,pass,ok⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj last
  unfold guard at pass
  split at pass
  · next guardOK =>
    obtain ⟨n,nv,req,_⟩ := second_shape a
    refine ⟨n.symm,nv.symm,?_,_,_,_,rfl,encodeRow_size _,?_,encodeRow_size _⟩
    · change (raw.extract 264 raw.size).size = _
      rw [ByteArray.size_extract,guardOK.2,Second.headerBytes,n]
      omega
    · rw [req,Reduction.Pending.bytes,ByteArray.size_append,ByteArray.size_append,
        ByteArray.size_append,encodeRow_size,fields_size,QuadField.encode_size,
        Cryptix.CertiBlake2b.Digest64.toBytes_size,guardOK.1]
  · cases pass

end Cryptix.CertiAkita.Direct.DigitCheck
