import Cryptix.CertiAkita.DirectTraceLine

/-!
# First reduction after the packed trace claim

The row index inside a 1,024-coefficient source ring is 4*j+k.
The low two point coordinates weight k. Bits 2 through 7 weight
the residue j modulo 64. The packed selector supplies the other
two bits of j. Zero extension fixes every omitted block.
-/

namespace Cryptix.CertiAkita.Direct.Tail

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F)
open QuadProduct (encodeRow)
open Fp128 (le le_size)

def pointSize (a : Profile) := Second.variables a
def blocks (a : Profile) := (Second.active a + 262143) / 262144
def active (a : Profile) := 262144 + 36864 * blocks a + 73728

def variables : Profile → Nat
  | .a26 | .a27 => 21
  | .c30 => 22

def height (a : Profile) := 8 * 64 * blocks a

def maxEnergy (a : Profile) :=
  262144 * (height a)^2 + 4096 * blocks a * 32768^2 + 32768 * blocks a * 8^2 + 73728

def quarter (sel : TraceLine.Selector) (t : Nat) :=
  let k := QuadField.u * QuadField.embed QuadField.half
  match t with
  | 0 => sel.low
  | 1 => k * (sel.low + sel.high)
  | 2 => sel.high
  | _ => k * (sel.high - sel.low)

def basisWeights (c : TraceLine.Claim) :=
  let w := Reduction.Projection.eqTable ((c.point.drop 2).take 6)
  (Array.range 256).map fun j => w[j%64]! * quarter c.sel (j/64)

structure Header where
  a : Profile
  prev : TraceLine.Claim
  opening : Image
  next : Image
  energy : Nat

def seed (h : Header) :=
  hashWithPersonal "IX.Akita.PFold03".toUTF8
    (framed [h.prev.bytes,encodeRow h.opening,le 4 2])

def lane (d : Digest64) (i : Nat) :=
  QuadShell.draw (hashWithPersonal "IX.Akita.PLane03".toUTF8 (framed [d.toBytes,le 8 i]))

def version := "IxNR1603".toUTF8
def productTag := "IX.Akita.NProd03"
def headerBytes := 528
def proofBytes (a : Profile) := headerBytes + 36 + 68*variables a

def Header.bytes (h : Header) :=
  version ++ encodeRow h.opening ++ encodeRow h.next ++ le 8 h.energy

def Header.prior (h : Header) :=
  framed ["IX.Akita.Nrg1603".toUTF8,h.prev.bytes,h.bytes,le 8 (variables h.a)]

end Cryptix.CertiAkita.Direct.Tail
