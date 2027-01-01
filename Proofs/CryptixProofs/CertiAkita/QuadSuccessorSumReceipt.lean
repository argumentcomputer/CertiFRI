import CryptixProofs.CertiAkita.QuadSuccessorSumSecurity

/-! The accepted wire lengths, original issue and exact outgoing point. -/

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

theorem widths (a : Profile) :
    proofSize a = 328 + 392*dimension a ∧ (proofSize a = 10520 ∨ proofSize a = 10912) := by
  cases a <;> decide +kernel

theorem round_length {V : Query → Digest64} {h : Header} {raw : ByteArray} {s : Stage}
    {b : E} {n off : ℕ} {c v : Cursor} (ok : rounds V h raw s b n off c = some v) :
    v.point.length = c.point.length + n := by
  induction n generalizing off c with
  | zero => rw [rounds] at ok;rw [Option.some.inj ok,Nat.add_zero]
  | succ n ih =>
    rw [rounds] at ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    have len := ih rest
    simp only [advance,List.length_append,List.length_cons,List.length_nil] at len
    omega

theorem stage_length {V : Query → Digest64} {h : Header} {raw : ByteArray} {s : Stage}
    {off : ℕ} {v : Claims} (ok : stage? V h raw off s = some v) :
    v.point.length = dimension h.profile := by
  unfold stage? at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,run,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,endOk⟩ := Option.bind_eq_some_iff.mp rest
  obtain rfl := Option.some.inj endOk
  simpa only [List.length_nil,zero_add] using round_length run

theorem measured {V : Query → Digest64} {r : Request} {raw : ByteArray} {v : Claims}
    (ok : reduce V r raw = some v) :
    raw.size = proofSize r.header.profile ∧
      r.header.packet.size + extra r.header.profile + raw.size < 100000 ∧
      v.point.length = dimension r.header.profile ∧
      v.bytes.size = 32*(dimension r.header.profile + 5) := by
  unfold reduce at ok
  obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
  have len := stage_length last
  unfold guard at guarded
  split at guarded
  · next good =>
    refine ⟨good.1,good.2,len,?_⟩
    rw [Claims.bytes,ByteArray.size_append,coordinates_size,coordinates_size,len,
      show (asList v.values).length = 5 by rfl,Nat.mul_add]
  · cases guarded

def Received (x : WideAir.Public) (p : PacketData) (last : Claims) :=
  ∃ r k ax, request? x p.bundle.packet p.bundle.extension = some r ∧
    reduce concrete r p.proof = some last ∧
    QuadFold.Run Cryptix.CertiWHIR.blake2bWhirOracle x p.bundle.packet blake r.issue k ax ∧
    r.header.profile = k.profile ∧ r.header.bytes = p.bundle.extension ∧
    p.bundle.extension.size = extra k.profile ∧ p.proof.size = proofSize k.profile ∧
    p.bundle.packet.size + p.bundle.extension.size + p.proof.size < 100000 ∧
    r.point.length = dimension k.profile ∧ last.point.length = dimension k.profile ∧
    last.bytes.size = 32*(dimension k.profile+5)

theorem received (x : WideAir.Public) (p : PacketData) (last : Claims)
    (ok : evaluate? x p.bundle.packet p.bundle.extension p.proof = some last) :
    Received x p last := by
  obtain ⟨r,first,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨k,ax,run,packet,ext,profile,sz,_,len,_,_⟩ := issued first
  obtain ⟨proof,cap,lastLen,bytes⟩ := measured rest
  rw [profile,packet,← sz] at cap
  rw [profile] at proof lastLen bytes
  exact ⟨r,k,ax,first,rest,run,profile,ext,sz,proof,cap,len,lastLen,bytes⟩

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
