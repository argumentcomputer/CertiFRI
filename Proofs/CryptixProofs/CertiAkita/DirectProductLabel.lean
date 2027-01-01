import CryptixProofs.CertiAkita.DirectProductBatch
import CryptixProofs.CertiAkita.DirectSequenceNative

/-!
# Actual product addresses and the two direct predecessors

The same product personalization occurs in both folds. The first
length-framed component contains a second frame starting with the
fold domain. The executable never supplies the point as advice.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape shape lanes Opened)
open QuadSuccessor.Radix16
open QuadCube (cube LowDegree)
open QuadRound (Wrong beginAt)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

open Fp128 (le le_size)
open DigitCheck (Edge Ready frame_size frame_nil frame_inj)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace)
open scoped Classical

def tag := "IX.Akita.QFus016".toUTF8

structure Query where
  pre : ByteArray
  alpha : E
  cursor : Cursor
  low : E
  high : E
  start : Bool
  nonce : ByteArray

def Query.parts (q : Query) :=
  [q.pre,QuadField.encode q.alpha,QuadField.encode q.cursor.claim,points q.cursor.point,
    QuadField.encode q.low,QuadField.encode q.high,le 8 q.cursor.point.length,
    le 1 (if q.start then 1 else 0),q.nonce]

def Query.live (e : Edge) (q : Query) :=
  q.pre.extract 8 24 = e.tag ∧ q.pre.size ≤ 32768 ∧
    q.cursor.point.length ≤ 28 ∧ q.nonce.size = 4

theorem query_size {e : Edge} {q : Query} (ok : q.live e) :
    (framed q.parts).size ≤ DigitCheck.limit := by
  obtain ⟨_,cap,len,nonce⟩ := ok
  simp only [Query.parts,frame_size,frame_nil,fields_size,QuadField.encode_size,
    le_size,nonce,← Nat.add_assoc]
  unfold DigitCheck.limit
  omega

def addr (e : Edge) (q : Query) (ok : q.live e) : Space :=
  ⟨tag,framed q.parts,rfl,query_size ok⟩

theorem recover {e f : Edge} {q r : Query} {hq : q.live e} {hr : r.live f}
    (eq : addr e q hq = addr f r hr) : q = r ∧ e = f := by
  have msg := congrArg Space.message eq
  simp only [addr] at msg
  have same := frame_inj (query_size hq) msg
  simp only [Query.parts,List.cons.injEq] at same
  obtain ⟨pre,a,v,xs,lo,hi,_,flag,nonce,_⟩ := same
  have start : q.start = r.start := by
    cases h : q.start <;> cases k : r.start <;> rw [h,k] at flag <;>
      exact False.elim ((by decide +kernel : _ ≠ _) flag)
  have shape := Edge.unique (hq.1.symm.trans
    ((congrArg (fun b : ByteArray => b.extract 8 24) pre).trans hr.1))
  exact ⟨Query.mk.injEq .. |>.mpr ⟨pre,QuadField.encode_injective a,
    Cursor.mk.injEq .. |>.mpr ⟨TraceLine.points_injective xs,QuadField.encode_injective v⟩,
    QuadField.encode_injective lo,QuadField.encode_injective hi,start,nonce⟩,shape⟩

/-- Reserve every address with the product personalization and
the visible edge tag. This also reserves malformed addresses with
the same prefix. Deciding membership requires no transcript decoder. -/
def region (e : Edge) (z : Space) :=
  z.personal = tag ∧ z.message.extract 16 32 = e.tag

theorem in_region {e : Edge} {q : Query} (h : q.live e) : region e (addr e q h) := by
  have head : (framed q.parts).extract 8 (8+q.pre.size) = q.pre := by
    rw [Query.parts,DigitCheck.frame_cons,← ByteArray.append_assoc]
    exact Direct.middle _ _ _ (le_size ..).symm (by rw [le_size])
  have length := congrArg ByteArray.size h.1
  rw [ByteArray.size_extract,Edge.length_tag] at length
  have read := congrArg (fun b : ByteArray => b.extract 8 24) head
  rw [ByteArray.extract_extract,Nat.min_eq_left (by omega),h.1] at read
  exact ⟨rfl,read⟩

theorem region_tag {e : Edge} {z : Space} (h : region e z) : z.personal = tag := h.1

theorem disjoint {e f : Edge} {z : Space} (a : region e z) (b : region f z) : e = f :=
  Edge.unique (a.2.symm.trans b.2)

theorem separate {e : Edge} {z : Space} (h : region e z) : ¬Sequential.reserved z := by
  have same := region_tag h
  have a : z.personal ≠ "IX.Akita.QRng016".toUTF8 := by rw [same];decide +kernel
  have b : z.personal ≠ "IX.Akita.QSum016".toUTF8 := by rw [same];decide +kernel
  have c : z.personal ≠ TraceLine.tag := by rw [same];decide +kernel
  rintro (h|h|h)
  · exact h.1.elim a b
  · exact h.1.elim a b
  · exact c h

def prefixBytes (h : Reduction.RangeContext) (sc : ByteArray) :=
  framed (h.prior ++ [h.bytes,sc,le 8 h.nv])

theorem prefix_live {s : Shape} {h : Reduction.RangeContext} {sc : ByteArray}
    (ready : Ready s h) (size : sc.size = Reduction.sumSize s.n) :
    (prefixBytes h sc).extract 8 24 = s.edge.tag ∧ (prefixBytes h sc).size ≤ 32768 := by
  have header := DigitCheck.header_size ready
  have small := size.trans_le s.fits.2.2.2.2.2.2
  have width := s.fits.2.2.2.1
  have len := s.fits.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,prior,cm,q,op⟩ := ready
  simp only [prefixBytes,prior,List.cons_append,List.nil_append]
  refine ⟨DigitCheck.first_part s.edge.length_tag,?_⟩
  simp only [frame_size,frame_nil,Edge.length_tag,cm,q,op,le_size,header,← Nat.add_assoc]
  clear * - small width len
  omega

end Cryptix.CertiAkita.Direct.Product
