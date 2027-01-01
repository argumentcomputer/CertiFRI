import Cryptix.CertiAkita.QuadFold

/-!
# Private p275 successor vector

The singleton quotient-free layout of §5.5, (76), and Appendix L.2.
Each main block stores all coefficients before moving to the next
digit. Compression uses bit planes and alternates F then H at each
depth. The input here is a private vector of field residues, never
a proof section. No setup-dependent equations are checked by the
range reader.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F)
open QuadRoot (Profile)

abbrev Columns (d n : Nat) := Fin n → Poly p d

structure Path (w : Nat) where
  main : Columns 256 (8*w)
  first : Columns 32 1024
  second : Columns 16 256

structure Witness (a : Profile) where
  response : Columns 1024 (3*(8*a.width))
  opening : Path (2*a.width)
  source : Path (4*a.width)

def limb {w : Nat} (j : Fin w) (i : Fin 3) : Fin (3*w) :=
  ⟨3*j.val+i.val,by omega⟩

def eStart (a : Profile) := 3*(8*a.width)*1024
def tStart (a : Profile) := eStart a + 8*(2*a.width)*256
def binaryStart (a : Profile) := tStart a + 8*(4*a.width)*256
def active (a : Profile) := binaryStart a + 1024*32 + 1024*32 + 256*16 + 256*16
def dimension : Profile → Nat
  | .nv30 => 26
  | .nv32 => 27

theorem geometry (a : Profile) :
    active a = 36864*a.width + 73728 ∧
    2^(dimension a-1) < active a ∧ active a < 2^dimension a ∧
    binaryStart a % 1024 = 0 ∧ active a % 1024 = 0 := by
  cases a <;> decide +kernel

def flatten {d n : Nat} (cs : Columns d n) : Array F :=
  (Vector.ofFn fun j : Fin n => Vector.ofFn (cs j)).flatten.toArray

def pack {a : Profile} (x : Witness a) : Array F :=
  flatten x.response ++ flatten x.opening.main ++ flatten x.source.main ++
    flatten x.source.first ++ flatten x.opening.first ++
    flatten x.source.second ++ flatten x.opening.second

def load (v : Array F) (offset : Nat) {d n : Nat} : Columns d n :=
  fun j k => v.getD (offset + j.val*d + k.val) 0

def unpack (a : Profile) (v : Array F) : Witness a :=
  let suffix := binaryStart a
  { response := load v 0
    opening := ⟨load v (eStart a), load v (suffix + 1024*32), load v (suffix + 1024*32 + 1024*32 + 256*16)⟩
    source := ⟨load v (tStart a), load v suffix, load v (suffix + 1024*32 + 1024*32)⟩ }

def balanced (x : F) : Bool := decide (x.val < 32768 ∨ p ≤ x.val + 32768)
def negativeBit (x : F) : Bool := x == 0 || x == -1

/-- Read the exact active prefix. The rest of the committed Boolean
domain is defined by zero extension and has no alternate encoding. -/
def read? (a : Profile) (v : Array F) : Option (Witness a) :=
  if v.size == active a && v.all balanced 0 (binaryStart a) &&
      v.all negativeBit (binaryStart a) v.size then some (unpack a v) else none

def pad (a : Profile) (v : Array F) : Fin (2^dimension a) → F :=
  fun k => if k.val < active a then v.getD k.val 0 else 0

end Cryptix.CertiAkita.QuadSuccessor
