import Cryptix.CertiAkita.QuadSuccessorPlan

/-!
# One private vector for the base-16 successor

Each signed main coefficient stores four adjacent base-16 digits.
The two low address bits select the digit. The binary suffix is
copied once. No independent auxiliary or original i16 row is sent.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F)
open QuadRoot (Profile Row Packet)

def start (a : Profile) := 4*binaryStart a
def length (a : Profile) := start a + 73728
def variables (a : Profile) := dimension a + 2
def blocks : Profile → Nat
  | .nv30 => 256
  | .nv32 => 512

theorem shape (a : Profile) :
    length a = 3*binaryStart a + active a ∧
    2^(variables a-1) < length a ∧ length a < 2^variables a ∧
    blocks a * 1024 * 1024 = 2^variables a ∧
    1024*1024 ≤ a.capacity ∧ 8*(16*blocks a)*256 = a.capacity ∧
    32*(2*blocks a)*256 ≤ a.capacity ∧ a.capacity ≤ QuadSetup.capacity := by
  cases a <;> decide +kernel

def small (x : F) : Bool := decide ((x+8).val < 16)

def digit (x : F) (i : Nat) : F :=
  Fin.ofNat p ((x+32768).val / 16^i % 16) - 8

def expand (a : Profile) (v : Array F) : Array F :=
  Array.ofFn fun i : Fin (length a) =>
    if i.val < start a then digit (v.getD (i.val/4) 0) (i.val%4)
    else v.getD (i.val - 3*binaryStart a) 0

def part (u : Array F) (i : Nat) (j : Fin 4) : F := u.getD (4*i+j.val) 0

def project (c : Fin 4 → F) : F :=
  c 0 + 16*c 1 + 256*c 2 + 4096*c 3 + 2184

def compact (a : Profile) (u : Array F) : Array F :=
  Array.ofFn fun i : Fin (active a) =>
    if i.val < binaryStart a then project (part u i.val)
    else u.getD (3*binaryStart a + i.val) 0

def valid (a : Profile) (u : Array F) : Bool :=
  u.size == length a && u.all small 0 (start a) && u.all negativeBit (start a) u.size

def matrix (s : Array F) : RingMatrix p 1024 1 1024 :=
  Poly.setupMatrix (fun i => s.getD i 0) 1024 1 1024

def block (a : Profile) (u : Array F) (b : Fin (blocks a)) : Columns 1024 1024 :=
  fun j k => u.getD ((b.val*1024 + j.val)*1024 + k.val) 0

def images (s : Array F) (a : Profile) (u : Array F) : Array F :=
  (Vector.ofFn fun b : Fin (blocks a) =>
    Poly.Packed.row (matrix s 0) (block a u b)).flatten.toArray

/-- B takes 32 balanced radix-16 planes for each native slice. -/
def planes (v : Array F) (n : Nat) : Columns 256 (8*(16*n)) :=
  fun j k => Gadget.balanced 8 32 (v.getD ((j.val/32)*256+k.val) 0) (j.val%32)

def outer (s v : Array F) (n : Nat) : Vector F 256 :=
  Poly.Packed.row (QuadMatrixCommit.matrix s 256 (16*n) 0) (planes v n)

def commit (s : Array F) (a : Profile) (u : Array F) : Row :=
  QuadCompress.compress s (outer s (images s a u) (blocks a))

def commit? (s : Array F) (a : Profile) (u : Array F) : Option Row :=
  if s.size == a.capacity && valid a u then some (commit s a u) else none

end Cryptix.CertiAkita.QuadSuccessor.Radix16
