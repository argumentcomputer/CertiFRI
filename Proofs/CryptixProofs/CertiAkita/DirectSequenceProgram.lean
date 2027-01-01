import CryptixProofs.CertiAkita.DirectRangeQrom
import CryptixProofs.CertiAkita.DirectNativeExact

/-!
# Sequential composition on the actual five proof sections

The range and line oracle programs share one address space. The
surrounding computations may use all the other responses and the
actual results of earlier checks. Their correctness and costs are
separate obligations. No pending claim or sum-check point is read
from an extra section.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Sequential

open DigitCheck (Edge Shape Ready Ticket Register localTo)
open TraceLine (Hash Claim)
open Reduction (Claims Pending)
open Qrom (Prover xor probability)
open LinkDigest (Space blake)
open OracleSplit (hide join)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

/-- The public input and five sections consumed by TraceLine.derive?. -/
structure Packet where
  x : Input
  cm : ByteArray
  arithmetic : ByteArray
  first : ByteArray
  second : ByteArray
  line : ByteArray

def Packet.fits (p : Packet) :=
  256+p.x.profile.heights+p.x.arithmeticSize+p.first.size+p.second.size+p.line.size < 100000 ∧
  256+p.x.profile.heights+p.x.arithmeticSize+p.first.size+p.second.size < 100000

def Packet.i (p : Packet) := 256+Reduction.headerBytes p.x.profile
def Packet.j (p : Packet) := p.i+Reduction.sumBytes p.x.profile
def Packet.k (p : Packet) := 256+Second.headerBytes p.x.profile
def Packet.l (p : Packet) := p.k+Reduction.sumSize (Second.variables p.x.profile)

def firstTicket (p : Packet) (h : Reduction.Header) : Ticket .first :=
  ⟨(DigitCheck.shape .first p.x.profile).wide,h.rangeContext,p.first.extract p.i p.j⟩

def secondTicket (p : Packet) (h : Second.Header) : Ticket .second :=
  ⟨(DigitCheck.shape .second p.x.profile).wide,h.rangeContext,p.second.extract p.k p.l⟩

structure Evaluation where
  point : List QuadField.E
  value : QuadField.E
  session : Digest64

def Evaluation.pending (e : Evaluation) (row : Image) : Pending :=
  ⟨row,e.point,e.value,e.session⟩

/-- Prior admission and the two product continuations. They can be
arbitrary functions of the measured packet and non-local answers.
The second header is always parsed against the first endpoint. -/
structure Surround where
  start : Hash → Packet → Option Reduction.Header
  product₁ : Hash → Packet → Reduction.Header → Claims → Option Evaluation
  product₂ : Hash → Packet → Second.Header → Claims → Option Evaluation

def reserved (z : Space) :=
  localTo .first z ∨ localTo .second z ∨ z.personal = TraceLine.tag

def outside := hide reserved

def start (f : Surround) (p : Packet) (H : Hash) : Option Reduction.Header := do
  guard p.fits
  f.start (outside H) p

def afterFirst (f : Surround) (p : Packet) (H : Hash) (h : Reduction.Header) :
    Option Pending := do
  let c ← (firstTicket p h).verify.run H
  let e ← f.product₁ (outside H) p h c
  return e.pending h.next

def first (f : Surround) (p : Packet) (H : Hash) :=
  (start f p H).bind (afterFirst f p H)

def nextHeader (p : Packet) (prev : Pending) : Option Second.Header := do
  guard (p.second.size = Second.proofBytes p.x.profile)
  Second.header? p.x.profile prev (p.second.extract 0 256) (p.second.extract 256 p.k)

def middle (f : Surround) (p : Packet) (H : Hash) :=
  (first f p H).bind (nextHeader p)

def afterSecond (f : Surround) (p : Packet) (H : Hash) (h : Second.Header) :
    Option Pending := do
  let c ← (secondTicket p h).verify.run H
  let e ← f.product₂ (outside H) p h c
  return e.pending h.next

def second (f : Surround) (p : Packet) (H : Hash) :=
  (middle f p H).bind (afterSecond f p H)

def lineTicket (a : Profile) (prev : Pending) (raw : ByteArray) : Option TraceLine.Ticket :=
  match cut : TraceLine.split? a prev with
  | none => none
  | some r =>
    match parse : TraceLine.read? a raw with
    | none => none
    | some m => some ⟨a,prev,raw,r,m,cut,parse⟩

def last (f : Surround) (p : Packet) (H : Hash) :=
  (second f p H).bind fun prev => lineTicket p.x.profile prev p.line

def execute (f : Surround) (p : Packet) (H : Hash) :=
  (last f p H).bind fun z => z.replay H

def select (f : Surround) (p : Packet) (H : Hash) : (e : Edge) → Option (Ticket e)
  | .first => (start f p H).map (firstTicket p)
  | .second => (middle f p H).map (secondTicket p)

/-- A successful run reaches both actual tickets. Its line input is
the commitment from the very second header used by the range check. -/
theorem reached {f : Surround} {p : Packet} {H : Hash} {out : Claim}
    (ok : execute f p H = some out) :
    ∃ a b ca cb z,
      select f p H .first = some a ∧ a.verify.run H = some ca ∧
      select f p H .second = some b ∧ b.verify.run H = some cb ∧
      last f p H = some z ∧ z.prev.cm = b.header.next ∧ z.replay H = some out := by
  obtain ⟨z,hit,endAt⟩ := Option.bind_eq_some_iff.mp ok
  have save := hit
  obtain ⟨prev,prevOk,read⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨h,mid,rest⟩ := Option.bind_eq_some_iff.mp prevOk
  obtain ⟨cb,sb,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨eb,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  have mid' := mid
  obtain ⟨_,head,_⟩ := Option.bind_eq_some_iff.mp mid
  obtain ⟨g,src,head⟩ := Option.bind_eq_some_iff.mp head
  obtain ⟨ca,sa,_⟩ := Option.bind_eq_some_iff.mp head
  refine ⟨firstTicket p g,secondTicket p h,ca,cb,z,?_,sa,?_,sb,save,?_,endAt⟩
  · rw [select,src,Option.map_some]
  · rw [select,mid',Option.map_some]
  · obtain rfl := Option.some.inj eq
    unfold lineTicket at read
    split at read
    · cases read
    · split at read
      · cases read
      · cases read
        rfl

end Cryptix.CertiAkita.Direct.Sequential
