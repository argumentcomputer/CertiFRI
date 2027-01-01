import CryptixProofs.CertiAkita.DirectSignedEquality

/-!
# Recovering prior fields at equal physical seeds

The partial commitment and the request are both length-framed.
The first request authenticates the original row through its
own commitment root. Distinct inputs with equal hash outputs
are explicitly retained as separate events.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical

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

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open QuadProduct (encodeRow encodeRow_size)
open DigitCheck (frame_size frame_nil frame_inj limit)
open Fp128 (le le_size)

def sourceMessage (h : Header) :=
  framed [h.q.bytes h.x,encodeRow h.opening,le 4 0]

def childMessage (h : Second.Header) :=
  framed [h.previous.bytes,encodeRow h.opening,le 4 1]

variable {x : Input}

theorem source_size (p : SourcePair x) : (sourceMessage p.h).size ≤ limit := by
  rw [sourceMessage,frame_size,frame_size,frame_size,frame_nil,le_size,encodeRow_size,
    request_size p.root.2.2]
  have room := (geometry p.h.x.profile).2.2.2.2.2
  unfold limit
  omega

theorem carried_size (p : CarriedPair x) : (childMessage p.h).size ≤ limit := by
  have room : Reduction.axes p.h.a ≤ 28 := by cases p.h.a <;> decide +kernel
  simp only [childMessage,frame_size,frame_nil,le_size,encodeRow_size,Pending.bytes,
    ByteArray.size_append,fields_size,p.length,QuadField.encode_size,Digest64.toBytes_size]
  unfold limit
  omega

theorem request_hash (x : Input) (q : OpeningRequestV1) :
    (q.bytes x).extract 232 296 = q.root.toBytes := by
  rw [OpeningRequestV1.bytes,ByteArray.append_assoc,ByteArray.append_assoc]
  apply Direct.middle
  · exact (header_size _).symm
  · rw [header_size,Digest64.toBytes_size]

def SourceHash (p q : SourcePair x) :=
  (sourceMessage p.h ≠ sourceMessage q.h ∧ parentSeed p.h = parentSeed q.h) ∨
  (p.h.cm ≠ q.h.cm ∧ root x p.h.cm = root x q.h.cm)

def CarriedHash (p q : CarriedPair x) :=
  childMessage p.h ≠ childMessage q.h ∧ Second.seed p.h = Second.seed q.h

theorem prior_source (p q : SourcePair x) (key : parentSeed p.h = parentSeed q.h)
    (safe : ¬SourceHash p q) :
    p.h.cm = q.h.cm ∧ p.h.q = q.h.q ∧ p.h.opening = q.h.opening := by
  have eq : sourceMessage p.h = sourceMessage q.h :=
    Classical.byContradiction fun ne => safe (.inl ⟨ne,key⟩)
  have data := frame_inj (source_size p) eq
  simp only [List.cons.injEq,p.bound,q.bound] at data
  obtain ⟨bytes,op,_⟩ := data
  have left := p.root
  have right := q.root
  rw [p.bound] at left
  rw [q.bound] at right
  have rt : root x p.h.cm = root x q.h.cm := by
    rw [← left.2.1,← right.2.1]
    apply Digest64.toBytes_injective
    rw [← request_hash x,← request_hash x,bytes]
  have cm : p.h.cm = q.h.cm := Classical.byContradiction fun ne => safe (.inr ⟨ne,rt⟩)
  have req := parse_canonical left
  rw [cm,bytes,parse_canonical right] at req
  exact ⟨cm,(Option.some.inj req).symm,QuadMatrixCommit.encodeRow_injective op⟩

theorem prior_child (p q : CarriedPair x) (key : Second.seed p.h = Second.seed q.h)
    (safe : ¬CarriedHash p q) :
    p.h.previous = q.h.previous ∧ p.h.opening = q.h.opening := by
  have eq : childMessage p.h = childMessage q.h :=
    Classical.byContradiction fun ne => safe ⟨ne,key⟩
  have data := frame_inj (carried_size p) eq
  simp only [List.cons.injEq] at data
  exact ⟨TraceLine.pending_injective data.1,QuadMatrixCommit.encodeRow_injective data.2.1⟩

end Cryptix.CertiAkita.Direct.Product.Physical
