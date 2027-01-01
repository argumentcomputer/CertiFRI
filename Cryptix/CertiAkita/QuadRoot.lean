import Cryptix.CertiAkita.QuadCheck
import Cryptix.CertiAkita.QuadProduct

/-!
# Direct matrix commitment for the p275 opening request

The root binds the compressed 16-coefficient image, the 280-byte public
context and a descriptor fixed by the selected profile. The AIR must
carry exactly that root. The returned request still needs an opening
proof at its derived point and session.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadRoot

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open QuadField (F p)
open Fp128 (le)
open QuadProduct (encodeRow)

inductive Profile where
  | nv30
  | nv32
  deriving DecidableEq, Repr

def Profile.nv : Profile → Nat
  | .nv30 => 30
  | .nv32 => 32

def Profile.logN : Profile → Nat
  | .nv30 => 24
  | .nv32 => 27

def Profile.width : Profile → Nat
  | .nv30 => 1024
  | .nv32 => 2048

def Profile.live (a : Profile) := 20 * 2^a.logN
def Profile.capacity (a : Profile) := 8192 * a.width

def select? (tailSize : Nat) : Option Profile :=
  if tailSize = 19984 then some .nv30
  else if tailSize = 20120 then some .nv32 else none

def tag := "IX.Akita.QRoot01"

/-- Version two fixes SHAKE256 paged setup, direct packing, a single
polynomial and two binary compression maps on each payload. The two widths are the number of
ring positions in a block and the number of blocks. -/
def descriptor (a : Profile) :=
  let start := "IX.Akita.QMat002".toUTF8 ++ le 16 p ++ Fp128.seed
  [2,a.nv,a.live,a.width,a.width,1024,1,256,1,65536,65536,8,8,1,2,
    256,1,256,2,128,32,1,16,1,64,267,24,1].foldl
    (fun bs x => bs ++ le 8 x) start

abbrev Row := Vector F 16

/-- A missing or invalid word cannot survive the complete round trip. -/
def parse? (cm : ByteArray) : Option Row := do
  guard (cm.size = 256)
  let row := Vector.ofFn fun i : Fin 16 =>
    (Fp128.readBounded? p cm (16*i.val)).getD 0
  guard (encodeRow row = cm)
  return row

structure Key where
  profile : Profile
  ctx : ByteArray
  row : Row
  size : ctx.size = 280
  deriving DecidableEq

def parts (key : Key) := [key.ctx,descriptor key.profile,encodeRow key.row]

def hash (key : Key) := WideAir.hashParts tag (parts key)

structure Packet where
  ctx : ByteArray
  cm : ByteArray
  air : ByteArray
  tail : ByteArray

def Packet.size (b : Packet) : Nat := b.ctx.size + b.cm.size + b.air.size + b.tail.size

def Packet.link (b : Packet) : QuadCheck.Packet :=
  let stop := b.tail.size-32
  ⟨b.ctx,b.air,b.tail.extract 0 stop,b.tail.extract stop b.tail.size⟩

def Packet.key? (b : Packet) : Option Key := do
  guard (b.size < 100000)
  if len : b.ctx.size = 280 then
    let a ← select? b.tail.size
    let row ← parse? b.cm
    return ⟨a,b.ctx,row,len⟩
  else none

def reduceWith (A : WhirHashOracle) (R : Key → Digest64) (H : QuadWire.Channel)
    (x : WideAir.Public) (b : Packet) : Option (OuterAirTransparentResult × QuadKernel.Checked) := do
  let key ← b.key?
  guard (Digest64.ofBytes? (b.air.extract 4 68) = some (R key))
  QuadCheck.reduceWith A H x b.link

theorem reduce_iff (A : WhirHashOracle) (R : Key → Digest64) (H : QuadWire.Channel)
    (x : WideAir.Public) (b : Packet) (o : OuterAirTransparentResult) (c : QuadKernel.Checked) :
    reduceWith A R H x b = some (o,c) ↔
      (∃ k, b.key? = some k ∧ Digest64.ofBytes? (b.air.extract 4 68) = some (R k)) ∧
      QuadCheck.reduceWith A H x b.link = some (o,c) := by
  simp only [reduceWith,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨k,key,_,ok,r⟩
    refine ⟨⟨k,key,?_⟩,r⟩
    unfold guard at ok
    split at ok
    · assumption
    · contradiction
  · rintro ⟨⟨k,key,ok⟩,r⟩
    exact ⟨k,key,(),by simp only [guard,ite_eq_left ok,Option.pure_def],r⟩

end Cryptix.CertiAkita.QuadRoot
