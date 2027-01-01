import CryptixProofs.CertiAkita.DirectTailReceipt
import CryptixProofs.CertiAkita.DirectTailProgram
import CryptixProofs.CertiAkita.DirectTailQrom
import CryptixProofs.CertiAkita.DirectTailLanesRead
import CryptixProofs.CertiAkita.DirectTailStable

/-!
# The new product experiment on the native packet

The previous reader supplies the entire claim. Its BLAKE2b
specialization, the full-width public input parser, the setup and
the packed-tail byte reader must all agree in the same execution.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F L model)
open QuadCube (cube)
open QuadRound (Wrong beginAt Hit)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash Register)
open Product (Query cursor cursor_advance)
open DigitCheck (Program andThen? run_next)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open OracleReplay (trace)
open scoped Classical

open Cryptix.CertiAkita.Direct.Sequential (Packet Public)
open Product.Physical (reader)

def Fits (b : Packet) (proof : ByteArray) :=
  wholeSize b.x b.first b.second b.line proof < 100000 ∧ proof.size = proofBytes b.x.profile

def Done (b : Packet) (proof : ByteArray) (H : Hash) (c : TraceLine.Claim)
    (h : Header) (s : Array F) (p : Pending) :=
  Fits b proof ∧ header? b.x.profile c (proof.extract 0 headerBytes) = some h ∧
  QuadSetup.derive? b.x.profile.capacity = some s ∧
  (program h s (tape H h) proof).run H = some p

def Before (front : Front) (b : Packet) (H : Hash) :=
  Sequential.execute (reader front) b H

def choose (front : Front) (b : Packet) (proof : ByteArray) (G : Hash) : Option Request := do
  let c ← Before front b G
  let h ← header? b.x.profile c (proof.extract 0 headerBytes)
  return ⟨h,proof⟩

theorem selected {front : Front} {b : Packet} {proof : ByteArray} {H : Hash}
    {c : TraceLine.Claim} {h : Header} {s : Array F} {p : Pending}
    (prev : Before front b H = some c) (done : Done b proof H c h s p) :
    choose front b proof (hide region H) = some ⟨h,proof⟩ := by
  have eq : Before front b (hide region H) = some c := (prefix_stable front b H).trans prev
  simp only [choose,eq,done.2.1,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

def native (v : Public) (front : Front) (b : Packet) (proof : ByteArray) :=
  native? front v.pins v.dimensions v.heights v.expected v.statement v.row
    b.cm b.arithmetic b.first b.second b.line proof

theorem native_iff {v : Public} {b : Packet} (valid : v.input = some b.x)
    (front : Front) (proof : ByteArray) (p : Pending) :
    native v front b proof = some p ↔
    ∃ c h s, Before front b blake = some c ∧ Done b proof blake c h s p := by
  unfold Public.input at valid
  rw [native,native?,valid,Option.bind_eq_bind,Option.bind_some,Before,
    Product.Physical.native]
  constructor
  · intro ok
    obtain ⟨cap,count,c,prev,replayed⟩ := derive_parts ok
    obtain ⟨_,h,s,parse,setup,ran⟩ := replay_parts replayed
    exact ⟨c,h,s,prev,⟨cap,count⟩,parse,setup,by rw [tape_blake,parsed_blake parse,ran]⟩
  · rintro ⟨c,h,s,prev,⟨cap,count⟩,parse,setup,ran⟩
    rw [tape_blake,parsed_blake parse] at ran
    simp only [derive?,cap,count,and_self,guard,ite_true,Option.bind_eq_bind,
      Option.pure_def,Option.bind_some,prev,replay?,parse,setup,ran]

theorem scope {v : Public} {b : Packet} {front : Front} {proof : ByteArray} {p : Pending}
    (valid : v.input = some b.x) (ok : native v front b proof = some p) (rest : ℕ) :
    let used := b.cm.size+b.arithmetic.size+b.first.size+b.second.size+b.x.profile.heights+
      b.line.size+proof.size
    b.x.profile = v.pins.profile ∧ b.x.live = v.dimensions.live ∧
    b.x.context = Native.context v.pins b.x.binding.statement v.dimensions v.heights ∧
    b.x.binding.vkAuth = v.pins.vkAuth ∧ v.statement.size = 197 ∧
    b.x.binding.statement = Cryptix.B2M16.root v.statement ∧
    v.expected = b.x.binding.statement.toBytes ∧ v.row = leafWire b.x.binding.statement ∧
    b.x.binding.claims = Cryptix.CertiBlake2b.hashWithPersonal claimTag v.row ∧
    used = subtotal v.pins.profile ∧ (used + rest < 100000 ↔ rest ≤ 99999 - subtotal v.pins.profile) := by
  obtain ⟨c,_,_,prev,_⟩ := (native_iff valid front proof p).mp ok
  rw [Before,Product.Physical.native,← Sequential.execute_blake,Sequential.ran_iff] at prev
  obtain ⟨r,run,_⟩ := prev
  obtain ⟨profile,live,ctx,key,len,root,dig,row,claims,amount⟩ := Sequential.scope valid run
  have arith : b.x.arithmeticSize = Budget.arithmetic b.x.profile := by
    rw [profile,← Native.arithmetic_eq]
    exact (Native.input_exact valid).2.2.2.2.2.1
  unfold Public.input at valid
  rw [native,native?,valid,Option.bind_eq_bind,Option.bind_some] at ok
  refine ⟨profile,live,ctx,key,len,root,dig,row,claims,?_⟩
  rw [← profile]
  exact allowance (rest:=rest) arith ok

end Cryptix.CertiAkita.Direct.Tail.Replay
