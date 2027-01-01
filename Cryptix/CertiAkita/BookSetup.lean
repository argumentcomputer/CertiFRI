import Cryptix.CertiAkita.BookOracleShape

/-!
# Shared public matrix for the three direct verifier profiles

Every role views a prefix of the same SHAKE256 stream. A wider
coefficient ring is made from consecutive base rings. There is
no prover-provided setup or offloaded setup claim. A page fails
closed if its 64 spare scalar candidates are exhausted.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.BookSetup

open Fp128 (q F)
open BookWire (Profile)
open BookOracle (Plan)

def nSlices (p : Plan) := max 1 p.slices
def maxBlocks (p : Plan) := (p.shape.blocks + nSlices p - 1) / nSlices p
def ratio (p : Plan) := p.shape.dimension / p.width
def aColumns (p : Plan) := 2^p.shape.positionBits * p.shape.innerDigits
def bStride (p : Plan) := p.innerRows * ratio p * p.shape.openDigits
def bColumns (p : Plan) := maxBlocks p * bStride p
def dColumns (p : Plan) := p.shape.blocks * p.shape.openDigits

def aCount (p : Plan) := p.innerRows * aColumns p * p.shape.dimension
def bCount (p : Plan) := p.rhs.cmRows * bColumns p * p.width
def dCount (p : Plan) := dColumns p * p.width

def need (p : Plan) := max (aCount p) (max (bCount p) (dCount p))

def size : Profile → Nat
  | .nv32 => 22544384
  | .nv30 => 11272192
  | .nv28 => 4194304

def sizes (p : Profile) : List Nat :=
  (List.range (BookOracle.shapes p).size).map fun i =>
    ((BookOracle.plan? p i).map need).getD 0

def pageFrom? (stream : ByteArray) (limit count : Nat) : Option (Array F) := do
  let mut out := Array.mkEmpty limit
  for j in [:count] do
    if let some x := Fp128.readScalar? stream (16*j) then
      out := out.push x
      if out.size == limit then break
  guard (out.size == limit)
  return out

def page? (i : Nat) : Option (Array F) :=
  pageFrom? (Sha3.shake256 (Fp128.pageInput Fp128.seed i) (16 * (4096 + 64))) 4096 (4096+64)

def derive? (p : Profile) : Option (Array F) := do
  let mut out := Array.mkEmpty (size p)
  for i in [:(size p)/4096] do
    let xs ← page? i
    out := out ++ xs
  guard (out.size == size p)
  return out

def small? (setup : Array F) : Option (Vector F 65536) :=
  let prefixBytes := setup.extract 0 65536
  if h : prefixBytes.size = 65536 then some ⟨prefixBytes,h⟩ else none

theorem page_ok {i xs} (read : page? i = some xs) : xs.size = 4096 := by
  unfold page? pageFrom? at read
  obtain ⟨out,_,h⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,ok,endEq⟩ := Option.bind_eq_some_iff.mp h
  cases endEq
  simp only [guard,beq_iff_eq] at ok
  split at ok
  · assumption
  · cases ok

end Cryptix.CertiAkita.BookSetup
