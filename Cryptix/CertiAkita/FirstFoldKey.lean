import Cryptix.CertiAkita.FirstFoldCodec
import Cryptix.CertiAkita.QuadraticResponse
import Cryptix.CertiAkita.Shallow

/-!
# Eight indexed challenges for the direct root verifier

This experimental transcript retains the dimension-64 fp128_dense
candidate decoder. It uses 128 bits of each digest. No security level
is assigned to the challenge distribution. The coordinates, scalar,
commitment, AIR link and D message are bound before each draw.
-/

namespace Cryptix.CertiAkita.OuterAir.FirstFold

open Fp128 Cryptix.CertiBlake2b
open Fp128.QuadraticRoot (Point Message)
open Fp128.QuadraticResponse (Challenges)

def personal := "Ix-Akita-Q2-FO01".toUTF8

theorem domains : personal.size = 16 ∧
    [personal, Work.freshPersonal, OuterAir.personal, OuterGkr.V2.personal,
      commitDomain, Shallow.personal, OuterRound.personal].Nodup := by decide +kernel

structure FoldKey where
  slot : Fin 8
  cm : Commitment
  link : Digest64
  point : Point
  value : Ext
  msg : Message

def FoldKey.input (k : FoldKey) : ByteArray :=
  OuterGkr.V2.octet k.slot.val.toUInt8 ++ (Fp128.encode k.cm ++
    (k.link.toBytes ++ (Ext.encodeList k.point.coords ++
      (k.value.encode ++ QuadraticRoot.encode k.msg))))

theorem FoldKey.size (k : FoldKey) : k.input.size = 1313 := by
  simp only [input,ByteArray.size_append,Fp128.encode_size,Digest64.toBytes_size,
    Ext.encodeList_size,k.point.size,Ext.encode_size,QuadraticRoot.encode_size]
  rfl

private theorem split {a b c d : ByteArray} (e : a ++ b = c ++ d) (len : a.size = c.size) :
    a = c ∧ b = d := by
  have h := ByteArray.append_inj_left e len
  rw [h,ByteArray.append_right_inj] at e
  exact ⟨h,e⟩

private theorem index_eq (i j : Fin 8) (e :
    OuterGkr.V2.octet i.val.toUInt8 = OuterGkr.V2.octet j.val.toUInt8) : i = j := by
  have h : i.val.toUInt8 = j.val.toUInt8 :=
    Option.some.inj (congrArg (fun b : ByteArray => b[0]?) e)
  have hs := congrArg UInt8.toNat h
  simp only [UInt8.toNat_ofNat'] at hs
  exact Fin.ext (by omega)

theorem FoldKey.injective {x y : FoldKey} (e : x.input = y.input) : x = y := by
  rw [input,input] at e
  obtain ⟨hi,h⟩ := split e rfl
  obtain ⟨hc,h⟩ := split h (by rw [Fp128.encode_size,Fp128.encode_size])
  obtain ⟨hl,h⟩ := split h (by rw [Digest64.toBytes_size,Digest64.toBytes_size])
  obtain ⟨hp,h⟩ := split h (by rw [Ext.encodeList_size,Ext.encodeList_size,x.point.size,y.point.size])
  obtain ⟨hv,hm⟩ := split h (by rw [Ext.encode_size,Ext.encode_size])
  have msg : x.msg = y.msg :=
    Option.some.inj (((QuadraticRoot.decode_iff _ _).mpr rfl).symm.trans
      ((QuadraticRoot.decode_iff _ _).mpr hm))
  have pt : x.point = y.point := by
    have hcoord := Ext.encodeList_injective hp
    exact Option.some.inj (((QuadraticRoot.Point.ofCoords_iff _ _).mpr rfl).symm.trans
          ((QuadraticRoot.Point.ofCoords_iff _ _).mpr hcoord))
  have slot := index_eq _ _ hi
  have cm := Fp128.encode_injective _ _ hc
  have link := Digest64.toBytes_injective hl
  have val := Ext.encode_injective hv
  cases x; cases y
  congr

abbrev Coins := FoldKey → Digest64

def blake (k : FoldKey) := hashWithPersonal personal k.input

def key (cm : Commitment) (r : Request) (p : Point) (msg : Message) (i : Fin 8) : FoldKey :=
  ⟨i,cm,r.link,p,r.value,msg⟩

def sample (d : Digest64) := Sparse.candidate (Qrom.unpack d).1.val

def draws (G : Coins) (cm : Commitment) (r : Request) (p : Point) (m : Message) :
    Challenges := Vector.ofFn fun i => sample (G (key cm r p m i))

theorem valid (G : Coins) (cm : Commitment) (r : Request) (p : Point) (m : Message)
    (i : Fin 8) : Sparse.Valid ((draws G cm r p m).get i) := by
  rw [draws,get_ofFn]
  exact Sparse.candidate_valid _ (Qrom.unpack _).1.isLt

theorem sampled_word (d : Digest64) : Sparse.encodeCandidate (sample d) = (Qrom.unpack d).1.val :=
  Sparse.encode_candidate _ (Qrom.unpack d).1.isLt

end Cryptix.CertiAkita.OuterAir.FirstFold
