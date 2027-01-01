import Cryptix.CertiAkita.QuadSuccessorRange

/-!
# Candidate commitment to a private successor

The first matrix consumes signed digits directly. Its 256 blocks
have 256 or 512 positions and 1024 coefficients per position. The
outer image uses eight planes and two negative-binary rows. This
standalone computation does not alter the request transcript.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadSuccessor.Next

open QuadField (p F)
open QuadRoot (Profile Row)

def positions : Profile → Nat
  | .nv30 => 256
  | .nv32 => 512

theorem shape (a : Profile) :
    256*positions a*1024 = 2^dimension a ∧
    positions a*1024 ≤ a.capacity ∧ 8*(4*256)*256 ≤ a.capacity ∧ 32768 ≤ a.capacity := by
  cases a <;> decide +kernel

def matrix (s : Array F) (a : Profile) : RingMatrix p 1024 1 (positions a) :=
  Poly.setupMatrix (fun i => s.getD i 0) 1024 1 (positions a)

def block (a : Profile) (v : Array F) (b : Fin 256) : Columns 1024 (positions a) :=
  fun j k => v.getD ((b.val*positions a + j.val)*1024 + k.val) 0

def images (s : Array F) (a : Profile) (v : Array F) : Array F :=
  (Vector.ofFn fun b : Fin 256 =>
    Poly.Packed.row (matrix s a 0) (block a v b)).flatten.toArray

def commit (s : Array F) (a : Profile) (v : Array F) : Row :=
  QuadCompress.compress s (QuadMatrixCommit.outer s (images s a v) 256)

/-- Check the exact setup capacity and reject malformed vectors
before evaluating the matrix products. -/
def commit? (s : Array F) (a : Profile) (v : Array F) : Option Row := do
  guard (s.size = a.capacity)
  let _ ← read? a v
  return commit s a v

end Cryptix.CertiAkita.QuadSuccessor.Next
