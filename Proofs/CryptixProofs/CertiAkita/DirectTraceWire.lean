import CryptixProofs.CertiAkita.DirectTracePolynomial
import CryptixProofs.CertiAkita.DirectOpeningCodec
import CryptixProofs.CertiAkita.LinkDigestSpace

/-!
# Exact PLine01 oracle addresses

The statement at this edge is the previous public commitment, point,
value and full session. The challenge absorbs those bytes and the
entire polynomial message with nonce. Equal query labels force equal
statements and polynomials, without any hash collision assumption.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.TraceLine

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F half embed u)
open Reduction (Pending)

open QuadField (K L model)
open QuadCube (basis)
open Polynomial (C X)

open Fp128 (le le_size)
open QuadProduct (encodeRow encodeRow_size)

theorem shape (a : Profile) :
    (Second.variables a = 22 ∧ degree a = 23 ∧ size a = 740) ∨
    (Second.variables a = 23 ∧ degree a = 24 ∧ size a = 772) := by
  cases a <;> decide +kernel

theorem exact_read {a : Profile} {b : ByteArray} {m : Message} (ok : read? a b = some m) :
    b.size = size a ∧ m.high.length = Second.variables a ∧ m.nonce.size = 4 ∧ m.bytes = b := by
  obtain ⟨_,fit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,same,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj last
  unfold guard at fit same
  split at fit
  · next f =>
    split at same
    · next h => exact ⟨f,h⟩
    · cases same
  · cases fit

theorem points_injective {xs ys : List E} (eq : points xs = points ys) : xs = ys := by
  have sz := congrArg ByteArray.size eq
  rw [fields_size,fields_size] at sz
  have len : xs.length = ys.length := by omega
  have undo (v : List E) : readPoints (points v) v.length 0 = some v := by
    apply readPoints_at
    rw [zero_add,← fields_size,ByteArray.extract_zero_size]
  have h := undo xs
  rw [eq,len,undo] at h
  exact (Option.some.inj h).symm

private theorem cut {a b c d : ByteArray} (h : a ++ b = c ++ d)
    (hb : b.size = d.size) : a = c ∧ b = d := by
  have sz := congrArg ByteArray.size h
  rw [ByteArray.size_append,ByteArray.size_append] at sz
  have eq := ByteArray.append_inj_left h (by omega)
  rw [eq,ByteArray.append_right_inj] at h
  exact ⟨eq,h⟩

theorem pending_injective {p q : Pending} (h : p.bytes = q.bytes) : p = q := by
  unfold Pending.bytes at h
  obtain ⟨h,s⟩ := cut h (by rw [Digest64.toBytes_size,Digest64.toBytes_size])
  obtain ⟨h,v⟩ := cut h (by rw [QuadField.encode_size,QuadField.encode_size])
  have cm := ByteArray.append_inj_left h (by rw [encodeRow_size,encodeRow_size])
  rw [cm,ByteArray.append_right_inj] at h
  have c := ((image_iff ..).mpr cm).symm.trans ((image_iff ..).mpr rfl)
  have ce := Option.some.inj c
  have pt := points_injective h
  have vv := QuadField.encode_injective v
  have ss := Digest64.toBytes_injective s
  cases p
  cases q
  exact Pending.mk.injEq .. |>.mpr ⟨ce.symm,pt,vv,ss⟩

structure Ticket where
  a : Profile
  prev : Pending
  bs : ByteArray
  r : Split
  m : Message
  split : split? a prev = some r
  read : read? a bs = some m

namespace Ticket

theorem fields (z : Ticket) : z.prev.point.length = Second.variables z.a + 2 := by
  obtain ⟨lo,whole,len⟩ := split_exact z.split
  rw [← whole,Split.whole,List.length_append,List.length_cons,List.length_cons]
  rw [Split.rest,List.length_append] at len
  omega

theorem input_size (z : Ticket) : z.prev.bytes.size = 256+32*(Second.variables z.a+2)+32+64 := by
  simp only [Pending.bytes,ByteArray.size_append,encodeRow_size,fields_size,fields,
    QuadField.encode_size,Digest64.toBytes_size]

theorem payload_size (z : Ticket) :
    (payload z.prev z.bs).size = 16 + z.prev.bytes.size + size z.a := by
  simp only [payload,framed,List.foldl,ByteArray.size_empty,ByteArray.size_append,
    le_size,(exact_read z.read).1]
  omega

def addr (z : Ticket) : LinkDigest.Space :=
  ⟨tag,payload z.prev z.bs,rfl,by
    rw [z.payload_size,z.input_size]
    cases z.a <;> decide +kernel⟩

theorem physical (z : Ticket) :
    z.addr.personal = tag ∧ z.addr.message = payload z.prev z.bs ∧
      (z.addr.message.size = 1876 ∨ z.addr.message.size = 1940) := by
  refine ⟨rfl,rfl,?_⟩
  change (payload z.prev z.bs).size = _ ∨ (payload z.prev z.bs).size = _
  rw [z.payload_size,z.input_size]
  cases z.a <;> decide +kernel

theorem recover {z t : Ticket} (eq : z.addr = t.addr) :
    z.prev = t.prev ∧ z.r = t.r ∧ z.m = t.m := by
  have h : payload z.prev z.bs = payload t.prev t.bs :=
    congrArg LinkDigest.Space.message eq
  have sz := congrArg ByteArray.size h
  rw [z.payload_size,t.payload_size,z.input_size,t.input_size] at sz
  have sh := shape z.a
  have th := shape t.a
  have n : Second.variables z.a = Second.variables t.a := by omega
  have len : z.bs.size = t.bs.size := by
    rw [(exact_read z.read).1,(exact_read t.read).1,size,size,degree,degree,n]
  simp only [payload,framed,List.foldl] at h
  obtain ⟨prefixEq,bs⟩ := cut h len
  obtain ⟨short,_⟩ := cut prefixEq (by rw [le_size,le_size])
  have same : z.prev.bytes.size = t.prev.bytes.size := by rw [z.input_size,t.input_size,n]
  have p := pending_injective (cut short same).2
  have rs := z.split
  unfold split? at rs
  rw [n,p] at rs
  have rr : z.r = t.r := Option.some.inj (rs.symm.trans t.split)
  have ms := z.read
  unfold read? size degree at ms
  rw [bs,n] at ms
  exact ⟨p,rr,Option.some.inj (ms.symm.trans t.read)⟩

end Ticket
end Cryptix.CertiAkita.Direct.TraceLine
