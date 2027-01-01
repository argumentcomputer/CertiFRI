import Cryptix.CertiAkita.QuadSuccessorRadix
import Cryptix.CertiAkita.QuadDraw

/-!
# Public challenge extension for the radix-16 successor

The extension is a version, the single compressed payload and one
LE32 nonce per draw. Each draw absorbs the original four sections,
the version, profile, payload, previous coordinates, index and nonce.
Success issues an evaluation point. It checks no sum-check messages.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F)
open QuadRoot (Profile Row Packet)

open QuadField (E)
open QuadProduct (encodeRow)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (ofP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle blake2bWhirOracle)

def version := "IxQR1601".toUTF8
def tag := "IX.Akita.QRng016"
def extra (a : Profile) := 264 + 4*dimension a

structure Header where
  packet : Packet
  profile : Profile
  row : Row
  nonces : ByteArray
  fits : nonces.size = 4*dimension profile
  cap : packet.size + extra profile < 100000

def Header.bytes (h : Header) := version ++ encodeRow h.row ++ h.nonces

def parse? (b : Packet) (raw : ByteArray) : Option Header := do
  guard (b.size + raw.size < 100000)
  let k ← (QuadFold.base b).key?
  let row ← QuadRoot.parse? (raw.extract 8 264)
  let ns := raw.extract 264 raw.size
  if fit : ns.size = 4*dimension k.profile then
    if cap : b.size + extra k.profile < 100000 then
      let h : Header := ⟨b,k.profile,row,ns,fit,cap⟩
      guard (h.bytes = raw)
      return h
    else none
  else none

def coordinates : List E → ByteArray
  | [] => .empty
  | x :: xs => QuadField.encode x ++ coordinates xs

def Header.nonce (h : Header) (i : Nat) := h.nonces.extract (4*i) (4*i+4)

def parts (h : Header) (xs : List E) :=
  [h.packet.ctx,h.packet.cm,h.packet.air,h.packet.tail,version,Fp128.le 8 h.profile.nv,
    encodeRow h.row,coordinates xs,Fp128.le 8 xs.length,h.nonce xs.length]

def challenge (h : Header) (xs : List E) : Digest64 := ofP3Digest (WideAir.hashParts tag (parts h xs))

def collect (oracle : List E → Digest64) : Nat → List E → Option (List E)
  | 0, xs => some xs
  | n+1, xs => do
    let x ← QuadDraw.draw? (oracle xs)
    collect oracle n (xs ++ [x])

structure Request where
  issue : QuadFold.Issue
  header : Header
  point : List E

def requestWith (A : WhirHashOracle) (R : QuadRoot.Key → Cryptix.CertiFRI.P3.Digest64)
    (H : QuadWire.Channel) (S : QuadFold.Statement → Cryptix.CertiFRI.P3.Digest64)
    (U : Header → List E → Digest64) (x : WideAir.Public) (b : Packet) (raw : ByteArray) :
    Option Request := do
  let h ← parse? b raw
  let out ← QuadFold.issueWith A R H S x b
  let pt ← collect (U h) (dimension h.profile) []
  return ⟨out,h,pt⟩

def request? := requestWith blake2bWhirOracle QuadRoot.hash QuadWire.concrete QuadFold.seed challenge

end Cryptix.CertiAkita.QuadSuccessor.Radix16
