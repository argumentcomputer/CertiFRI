import Cryptix.CertiAkita.QuadKernel

/-!
# Candidate quadratic requests from real wide AIR bytes

The 64-byte fixture root is read from the checked AIR. This entry
checks the field conversion and sumcheck endpoint and returns a PCS
obligation. The previous base-field commitment cannot authenticate
the new field or the new point.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadCheck

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle blake2bWhirOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open WideAir (Public)
open QuadWire (Channel)
open QuadKernel (Checked)

structure Packet where
  ctx : ByteArray
  air : ByteArray
  quad : ByteArray
  value : ByteArray

def prepareWith (A : WhirHashOracle) (x : Public) (b : Packet) :
    Option OuterAirTransparentResult := do
  guard (LinkWire.validContext b.ctx && b.air.size > 0 && b.air.size ≤ 2^20)
  let root ← Digest64.ofBytes? (b.air.extract 4 68)
  WideAir.requestWith A x (b.ctx.extract 16 280) root b.air

def value? (bytes : ByteArray) : Option QuadField.E := do
  guard (bytes.size == 32)
  QuadField.read? bytes 0

def reduceWith (A : WhirHashOracle) (H : Channel) (x : Public) (b : Packet) :
    Option (OuterAirTransparentResult × Checked) := do
  let v ← value? b.value
  let o ← prepareWith A x b
  let c ← QuadKernel.reduce? H b.ctx b.air b.quad o v
  return (o,c)

def request? (x : Public) (b : Packet) : Option QuadWire.Request :=
  (reduceWith blake2bWhirOracle QuadWire.concrete x b).map fun out => out.2.request

theorem value_iff (bytes : ByteArray) (v : QuadField.E) :
    value? bytes = some v ↔ bytes = QuadField.encode v := by
  constructor
  · intro h
    obtain ⟨_,ok,read⟩ := Option.bind_eq_some_iff.mp h
    have size : bytes.size = 32 := by
      simp only [guard,beq_iff_eq] at ok
      split at ok
      · assumption
      · contradiction
    have eq := (QuadField.read_iff ..).mp read
    rw [Nat.zero_add,← size,ByteArray.extract_zero_size] at eq
    exact eq
  · rintro rfl
    simp only [value?,QuadField.encode_size,beq_self_eq_true,guard,ite_true,Option.bind_eq_bind,
      Option.pure_def,Option.bind_some,QuadField.roundtrip]

theorem reduce_iff (A : WhirHashOracle) (H : Channel) (x : Public) (b : Packet)
    (o : OuterAirTransparentResult) (c : Checked) :
    reduceWith A H x b = some (o,c) ↔
      ∃ v, b.value = QuadField.encode v ∧ prepareWith A x b = some o ∧
        QuadKernel.reduce? H b.ctx b.air b.quad o v = some c := by
  simp only [reduceWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,value_iff]
  constructor
  · rintro ⟨v,h,_,a,_,r,rfl,rfl⟩
    exact ⟨v,h,a,r⟩
  · rintro ⟨v,h,a,r⟩
    exact ⟨v,h,o,a,c,r,rfl,rfl⟩

end Cryptix.CertiAkita.QuadCheck
