import CryptixProofs.CertiAkita.QuadSuccessorSumHit

/-!
# Physical sum-check addresses

The suffix of each query encodes all fields of the marked-draw
test. Equality of addresses recovers these fields by working back
from fixed-size parts. This permits an arbitrary measured packet,
including arbitrary previous message bytes.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F K L E scalar model)
open QuadRoot (Profile Row Packet)
open Nibble (Table value)
open QuadCube (basis cube)
open Polynomial (C X)
open scoped Classical

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space blake payload put put_size put_inj)
open LinkPath (Hash)
open Qrom (Prover probability xor)
open Fp128 (le le_size)

open QuadProduct (encodeRow encodeRow_size)

theorem asList_inj {x y : Values} (eq : asList x = asList y) : x = y := by
  simp only [asList,List.cons.injEq,and_true] at eq
  funext i
  fin_cases i
  · exact eq.1
  · exact eq.2.1
  · exact eq.2.2.1
  · exact eq.2.2.2.1
  · exact eq.2.2.2.2

theorem code_inj {p q : Phase} {i j : Bool} (eq : le 8 (p.code i) = le 8 (q.code j)) :
    p = q ∧ i = j := by
  have small (a : Phase) (b : Bool) : a.code b < 2048 := by cases a <;> cases b <;> decide
  have same : p.code i = q.code j := congrArg Fin.val
    (QuadLane.index_injective (i:=⟨_,small p i⟩) (j:=⟨_,small q j⟩) eq)
  cases p <;> cases q <;> cases i <;> cases j <;> simp_all [Phase.code]

theorem profile_inj {a b : Profile} (eq : le 8 a.nv = le 8 b.nv) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim ((by decide +kernel : le 8 30 ≠ le 8 32) eq)
  · exact False.elim ((by decide +kernel : le 8 32 ≠ le 8 30) eq)
  · rfl

theorem arity (q : Query) (ok : q.live) :
    q.terms.length = if !q.terms.isEmpty then q.stage.phase.degree else 0 := by
  obtain h|h := ok.2.2.2.1
  · rw [List.eq_nil_of_length_eq_zero h];rfl
  · have ne : q.terms ≠ [] := by
      intro eq
      rw [eq,List.length_nil] at h
      cases hs : q.stage.phase <;> rw [hs] at h <;> contradiction
    simp [ne,h]

theorem payload_size (q : Query) (ok : q.live) :
    (payload q.parts).size = q.header.packet.size + extra q.header.profile + q.previous.size +
      644 + 32*q.stage.target.length + 32*q.cursor.point.length + 32*q.terms.length := by
  simp only [payload,Query.parts,List.foldl,put_size,ByteArray.size_empty,bytes_size,
    encodeRow_size,coordinates_size,le_size,QuadField.encode_size,asList,List.length_cons,
    List.length_nil,ok.2.2.2.2,QuadRoot.Packet.size]
  omega

def addr (q : Query) (ok : q.live) : Space :=
  ⟨sumTag.toUTF8,payload q.parts,rfl,by
    rw [payload_size q ok]
    have cap := q.header.cap
    have count := (profile_width q.header.profile).2.1
    have deg : q.stage.phase.degree ≤ 9 := by cases q.stage.phase <;> decide
    unfold Query.live at ok
    omega⟩

theorem addr_code (q : Query) (ok : q.live) : LinkCoin.tagCode (addr q ok) = 283 := by
  change LinkCoin.code sumTag.toUTF8 = _
  decide +kernel

theorem addr_blake (q : Query) (ok : q.live) : blake (addr q ok) = concrete q :=
  LinkDigest.concrete_eq _ _

theorem addr_inj {q r : Query} {hq : q.live} {hr : r.live} (eq : addr q hq = addr r hr) :
    q.header.profile = r.header.profile ∧ q.header.row = r.header.row ∧ q.stage = r.stage ∧
    q.beta = r.beta ∧ q.cursor = r.cursor ∧ q.terms = r.terms := by
  have e := congrArg Space.message eq
  change payload q.parts = payload r.parts at e
  simp only [payload,Query.parts,List.foldl] at e
  obtain ⟨e,_⟩ := put_inj e (.inr (hq.2.2.2.2.trans hr.2.2.2.2.symm))
  obtain ⟨e,p⟩ := put_inj e (.inr (by rw [le_size,le_size]))
  have profile := profile_inj p
  obtain ⟨e,i⟩ := put_inj e (.inr (by rw [le_size,le_size]))
  have lt {v : Query} (h : v.live) : v.cursor.point.length < 2048 :=
    h.2.2.1.trans_le ((profile_width _).2.1.trans (by decide))
  have idx : q.cursor.point.length = r.cursor.point.length := congrArg Fin.val
    (QuadLane.index_injective (i:=⟨_,lt hq⟩) (j:=⟨_,lt hr⟩) i)
  obtain ⟨e,code⟩ := put_inj e (.inr (by rw [le_size,le_size]))
  obtain ⟨phase,nonempty⟩ := code_inj code
  have len : q.terms.length = r.terms.length := by rw [arity q hq,arity r hr,nonempty,phase]
  obtain ⟨e,terms⟩ := put_inj e (.inr (by rw [coordinates_size,coordinates_size,len]))
  obtain ⟨e,point⟩ := put_inj e (.inr (by rw [coordinates_size,coordinates_size,idx]))
  obtain ⟨e,claim⟩ := put_inj e (.inr (by rw [QuadField.encode_size,QuadField.encode_size]))
  obtain ⟨e,beta⟩ := put_inj e (.inr (by rw [QuadField.encode_size,QuadField.encode_size]))
  obtain ⟨e,values⟩ := put_inj e (.inr (by rw [coordinates_size,coordinates_size];rfl))
  obtain ⟨e,target⟩ := put_inj e (.inr (by rw [coordinates_size,coordinates_size,hq.2.1,hr.2.1,profile]))
  obtain ⟨_,row⟩ := put_inj e (.inr (by rw [encodeRow_size,encodeRow_size]))
  refine ⟨profile,QuadMatrixCommit.encodeRow_injective row,?_,QuadField.encode_injective beta,
    ?_,coordinates_injective terms⟩
  · change Stage.mk q.stage.phase q.stage.target q.stage.initial =
        Stage.mk r.stage.phase r.stage.target r.stage.initial
    rw [phase,coordinates_injective target,asList_inj (coordinates_injective values)]
  · exact congrArg₂ Cursor.mk (coordinates_injective point) (QuadField.encode_injective claim)

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
