import Cryptix.CertiAkita.QuadRoot
import Cryptix.CertiAkita.QuadShell
import Cryptix.CertiAkita.QuadMatrixCommit
import Cryptix.CertiAkita.QuadCompress

/-!
# Pinned p275 commitment, opening image and first challenge

The public tail contains the link, claimed extension value and the
compressed D image. Both F and H have two negative-binary layers.
The single permitted nonce is zero. The result determines the
challenge for every block and still requires a checked response.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadFold

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Cryptix.CertiBlake2b.P3Bridge (ofP3Digest)
open QuadField (F)
open QuadRoot (Profile Packet Key Row)
open QuadProduct (encodeRow)
open Fp128 (le)

def sourceRow (s cells : Array F) (a : Profile) :=
  QuadMatrixCommit.outer s (QuadMatrixCommit.images s cells a.width a.width) a.width

def commitment (s cells : Array F) (a : Profile) : Row :=
  QuadCompress.compress s (sourceRow s cells a)

def base (b : Packet) : Packet := {b with tail := b.tail.extract 0 (b.tail.size-256)}

def image (b : Packet) : ByteArray := b.tail.extract (b.tail.size-256) b.tail.size

structure Statement where
  root : Digest64
  request : QuadWire.Request
  opening : Row

def foldTag := "IX.Akita.QFold01"

def Statement.parts (s : Statement) :=
  [s.root.toBytes,s.request.bytes,encodeRow s.opening,le 4 0]

def seed (s : Statement) := WideAir.hashParts foldTag s.parts

def lane (d : Digest64) (i : Fin 2048) :=
  QuadShell.draw (ofP3Digest (WideAir.hashParts "IX.Akita.QLane01" [d.toBytes,le 8 i.val]))

structure Issue where
  air : OuterAirTransparentResult
  checked : QuadKernel.Checked
  opening : Row
  challenge : Digest64

def Issue.statement (out : Issue) : Statement :=
  ⟨out.air.root0,out.checked.request,out.opening⟩

def issueWith (A : WhirHashOracle) (R : Key → Digest64) (H : QuadWire.Channel)
    (S : Statement → Digest64) (x : WideAir.Public) (b : Packet) : Option Issue := do
  guard (b.size < 100000)
  let row ← QuadRoot.parse? (image b)
  let (o,c) ← QuadRoot.reduceWith A R H x (base b)
  return ⟨o,c,row,S ⟨o.root0,c.request,row⟩⟩

theorem issue_iff (A : WhirHashOracle) (R : Key → Digest64) (H : QuadWire.Channel)
    (S : Statement → Digest64) (x : WideAir.Public) (b : Packet) (out : Issue) :
    issueWith A R H S x b = some out ↔
      b.size < 100000 ∧ QuadRoot.parse? (image b) = some out.opening ∧
      QuadRoot.reduceWith A R H x (base b) = some (out.air,out.checked) ∧
      out.challenge = S out.statement := by
  constructor
  · intro h
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row,read,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨o,c⟩,replay,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    refine ⟨?_,read,replay,rfl⟩
    unfold guard at ok
    split at ok
    · assumption
    · cases ok
  · rintro ⟨ok,read,replay,e⟩
    simp only [issueWith,guard,ite_eq_left ok,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,read,replay]
    rw [Issue.statement] at e
    rw [← e]

end Cryptix.CertiAkita.QuadFold
