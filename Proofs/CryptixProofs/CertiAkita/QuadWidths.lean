import CryptixProofs.CertiAkita.QuadRun

/-! # Exact field, session and request widths at an accepted reduction -/

namespace Cryptix.CertiAkita.QuadGame

open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Cryptix.CertiFRI.P3 (Digest64)
open QuadWire (Request)
open QuadField (E encode encode_size)

private theorem point_bytes (xs : List E) (acc : ByteArray) :
    (xs.foldl (fun bs x => bs ++ encode x) acc).size = acc.size + xs.length*32 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,ByteArray.size_append,encode_size,List.length_cons]
    omega

theorem request_size (q : Request) : q.bytes.size = q.point.size * 32 + 64 + 32 := by
  rw [Request.bytes,ByteArray.size_append,ByteArray.size_append,← Array.foldl_toList,
    point_bytes,Array.length_toList,ByteArray.size_empty,Nat.zero_add,Digest64.toBytes_size,
    encode_size]

variable {A : WhirHashOracle} {x : WideAir.Public} {b : QuadCheck.Packet}
    {H : LinkPath.Hash} {o : OuterAirTransparentResult} {c : QuadKernel.Checked}
    {a : LinkAxis.Axes}

theorem Run.widths (r : Run A x b H o c a) :
    b.value.size = 32 ∧ c.request.session.toBytes.size = 64 ∧
    o.root0.toBytes.size = 64 ∧ c.request.point.size = c.header.nv ∧
    ((c.header.nv = 30 ∧ b.quad.size = 19952 ∧ c.request.bytes.size = 1056) ∨
     (c.header.nv = 32 ∧ b.quad.size = 20088 ∧ c.request.bytes.size = 1120)) := by
  obtain ⟨_,guarded,_⟩ := Option.bind_eq_some_iff.mp r.factor
  have count : c.request.point.size = c.header.nv := by
    rw [r.point]
    simp only [guard,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at guarded
    split at guarded
    · exact (by assumption : c.endState.point.size = c.header.nv ∧
        (c.header.nv = 30 ∨ c.header.nv = 32)).1
    · contradiction
  refine ⟨by rw [r.value,encode_size],Digest64.toBytes_size _,Digest64.toBytes_size _,count,?_⟩
  rw [request_size,count,r.header.length]
  rcases r.header.selected with h | h
  · left; rw [h]; exact ⟨rfl,rfl,rfl⟩
  · right; rw [h]; exact ⟨rfl,rfl,rfl⟩

end Cryptix.CertiAkita.QuadGame
