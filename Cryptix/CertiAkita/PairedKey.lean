import Cryptix.CertiAkita.FirstFoldWire

/-!
# Domain-separated two-response transcript

Each query binds the statement, the actual AIR link, the point, the scalar,
the D payload and all 512 quadratic partials, in that order. The last
five bytes are the lane index and a four-byte prover nonce. A separate
work-only lane is checked before evaluating the response rows.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired

open Fp128 Cryptix.CertiBlake2b OuterGkr
open Fp128.QuadraticRoot (Point Message Partials)
open Fp128.QuadraticResponse (Challenges)

def personal := "Ix-Akita-Q2-PF01".toUTF8

theorem domains : personal.size = 16 ∧
    [personal, FirstFold.personal, Work.freshPersonal, OuterAir.personal, V2.personal,
      commitDomain, Shallow.personal, OuterRound.personal].Nodup := by decide +kernel

structure Statement where
  cm : Commitment
  link : Digest64
  point : Point
  value : Ext
  msg : Message
  es : Partials

abbrev Ticket := Statement × V2.Nonce
abbrev Coins := Ticket × Fin 17 → Digest64
abbrev Answers := Fin 17 → Digest64

def statement (cm : Commitment) (r : Request) (p : Point) (o : FirstFold.Opening) :
    Statement := ⟨cm,r.link,p,r.value,o.msg,o.partials⟩

def Statement.input (x : Statement) : ByteArray :=
  Fp128.encode x.cm ++ (x.link.toBytes ++ (Ext.encodeList x.point.coords ++
    (x.value.encode ++ (QuadraticRoot.encode x.msg ++ FirstFold.words x.es))))

def lane (x : Statement) (j : Fin 17) := x.input ++ V2.octet j.val.toUInt8

def input (k : Ticket × Fin 17) := lane k.1.1 k.2 ++ k.1.2.val

def blake (k : Ticket × Fin 17) := hashWithPersonal personal (input k)

def answers (G : Coins) (x : Ticket) : Answers := fun j => G (x,j)

def work (d : Digest64) := decide ((Qrom.unpack d).2.2.2.val < 2^110)

def batch (vs : Fin 8 → Digest64) : Challenges :=
  Vector.ofFn (fun j => FirstFold.sample (vs j))

def left (h : Answers) := batch (fun i => h ⟨i.val,by omega⟩)
def right (h : Answers) := batch (fun i => h ⟨8+i.val,by omega⟩)

theorem valid (vs : Fin 8 → Digest64) (i : Fin 8) : Sparse.Valid ((batch vs).get i) := by
  rw [batch,get_ofFn]
  exact Sparse.candidate_valid _ (Qrom.unpack _).1.isLt

theorem statement_size (x : Statement) : x.input.size = 17696 := by
  simp only [Statement.input,ByteArray.size_append,Fp128.encode_size,Digest64.toBytes_size,
    Ext.encodeList_size,x.point.size,Ext.encode_size,QuadraticRoot.encode_size,FirstFold.words_size]

theorem lane_size (x : Statement) (i : Fin 17) : (lane x i).size = 17697 := by
  rw [lane, ByteArray.size_append, statement_size]
  rfl

theorem input_size (k : Ticket × Fin 17) : (input k).size = 17701 := by
  rw [input,ByteArray.size_append,lane_size,k.1.2.property]

private theorem pieces {a b c d : ByteArray} (h : a ++ b = c ++ d) (size : a.size = c.size) :
    a = c ∧ b = d := by
  have e := ByteArray.append_inj_left h size
  rw [e,ByteArray.append_right_inj] at h
  exact ⟨e,h⟩

theorem statement_injective {x y : Statement} (h : x.input = y.input) : x = y := by
  rw [Statement.input,Statement.input] at h
  obtain ⟨hc,h⟩ := pieces h (by rw [Fp128.encode_size,Fp128.encode_size])
  obtain ⟨hl,h⟩ := pieces h (by rw [Digest64.toBytes_size,Digest64.toBytes_size])
  obtain ⟨hp,h⟩ := pieces h (by rw [Ext.encodeList_size,Ext.encodeList_size,x.point.size,y.point.size])
  obtain ⟨hv,h⟩ := pieces h (by rw [Ext.encode_size,Ext.encode_size])
  obtain ⟨hm,he⟩ := pieces h (by rw [QuadraticRoot.encode_size,QuadraticRoot.encode_size])
  have msg : x.msg = y.msg :=
    Option.some.inj (((QuadraticRoot.decode_iff _ _).mpr rfl).symm.trans
      ((QuadraticRoot.decode_iff _ _).mpr hm))
  have es : x.es = y.es :=
    Option.some.inj (((FirstFold.words_iff _ _).mpr rfl).symm.trans
      ((FirstFold.words_iff _ _).mpr he))
  have point : x.point = y.point :=
    Option.some.inj (((Point.ofCoords_iff _ _).mpr rfl).symm.trans
      ((Point.ofCoords_iff _ _).mpr (Ext.encodeList_injective hp)))
  have cm := Fp128.encode_injective _ _ hc
  have link := Digest64.toBytes_injective hl
  have value := Ext.encode_injective hv
  cases x; cases y
  congr

theorem input_injective {x y : Ticket × Fin 17} (h : input x = input y) : x = y := by
  rw [input,input] at h
  obtain ⟨hl,hn⟩ := pieces h (by rw [lane_size,lane_size])
  rw [lane,lane] at hl
  obtain ⟨hx,hj⟩ := pieces hl (by rw [statement_size,statement_size])
  have eq : x.2.val.toUInt8 = y.2.val.toUInt8 :=
    Option.some.inj (congrArg (fun b : ByteArray => b[0]?) hj)
  have hv := congrArg UInt8.toNat eq
  simp only [UInt8.toNat_ofNat'] at hv
  exact Prod.ext (Prod.ext (statement_injective hx) (Subtype.ext hn)) (Fin.ext (by omega))

end Cryptix.CertiAkita.OuterAir.Paired
