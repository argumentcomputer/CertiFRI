import CheckBindingTraceBytes

/-!
# The 192 G rows are connected by their actual output bits

A column feeds the diagonals of the same round. The diagonals feed
the next round. Each connection reuses the field cells of the second
half of a G row. The native compression operations below occur in the
proof of equivalence and in honest witness generation.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimTrace

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake
open Cryptix.CertiBlake2b
open Fp128 (F)

open Compression (Four Round Working)

def zero (xs : List F) := xs.all (· == 0)

theorem zero_append (xs ys : List F) : zero (xs ++ ys) = (zero xs && zero ys) :=
  List.all_append

structure Ends where
  a : Word
  b : Word
  c : Word
  d : Word

def ends (r : Row) : Ends :=
  ⟨r.second.a.out,r.second.b,r.second.c.out,r.second.d⟩

private def expected (v : OuterBlake.State) : Ends :=
  ⟨word v.1,word v.2.1,word v.2.2.1,word v.2.2.2⟩

theorem ends_witness (a b c d x y : UInt64) :
    ends (witness a b c d x y) = expected (mix a b c d x y) := by
  rw [←witness_result]
  simp only [ends,expected,witness,Row.result,Half.result,half,addition,value_word]

def colState (t : Four) : Sixteen :=
  let a := ends t.r0
  let b := ends t.r1
  let c := ends t.r2
  let d := ends t.r3
  sixteen a.a b.a c.a d.a a.b b.b c.b d.b a.c b.c c.c d.c a.d b.d c.d d.d

def diagState (t : Four) : Sixteen :=
  let a := ends t.r0
  let b := ends t.r1
  let c := ends t.r2
  let d := ends t.r3
  sixteen a.a b.a c.a d.a d.b a.b b.b c.b c.c d.c a.c b.c b.d c.d d.d a.d

theorem columns_out (s : Working) (m : Block) :
    colState (Compression.columns s m) = state (roundCol s m) := by
  simp only [colState,Compression.columns,ends_witness,state,expected,roundCol]

theorem diagonals_out (s : Working) (m : Block) :
    diagState (Compression.diagonals s m) = state (roundDiag s m) := by
  simp only [diagState,Compression.diagonals,ends_witness,state,expected,roundDiag]

def colGates (t : Four) (s m : Sixteen) :=
  t.r0.gates (s 0) (s 4) (s 8) (s 12) (m 0) (m 1) ++
  t.r1.gates (s 1) (s 5) (s 9) (s 13) (m 2) (m 3) ++
  t.r2.gates (s 2) (s 6) (s 10) (s 14) (m 4) (m 5) ++
  t.r3.gates (s 3) (s 7) (s 11) (s 15) (m 6) (m 7)

def diagGates (t : Four) (s m : Sixteen) :=
  t.r0.gates (s 0) (s 5) (s 10) (s 15) (m 8) (m 9) ++
  t.r1.gates (s 1) (s 6) (s 11) (s 12) (m 10) (m 11) ++
  t.r2.gates (s 2) (s 7) (s 8) (s 13) (m 12) (m 13) ++
  t.r3.gates (s 3) (s 4) (s 9) (s 14) (m 14) (m 15)

def roundGates (r : Round) (s m : Sixteen) :=
  colGates r.columns s m ++ diagGates r.diagonals (colState r.columns) m

theorem round_length (r : Round) (s m : Sixteen) :
    (roundGates r s m).length = 8 * 524 := by
  simp only [roundGates,colGates,diagGates,List.length_append,Row.shape]

attribute [local irreducible] Row.gates word

theorem col_zero (t : Four) (s : Working) (m : Block) :
    zero (colGates t (state s) (block m)) = t.colOK s m := by
  simp only [colGates,zero_append]
  rfl

theorem diag_zero (t : Four) (s : Working) (m : Block) :
    zero (diagGates t (state s) (block m)) = t.diagOK s m := by
  simp only [diagGates,zero_append]
  rfl

theorem round_iff (r : Round) (s : Working) (m : Block) (i : ℕ) :
    zero (roundGates r (state s) (schedule i (block m))) = true ↔ r.check i s m = true := by
  rw [roundGates,zero_append,schedule_eq,col_zero,Compression.Round.check]
  dsimp only
  rw [Bool.and_eq_true,Bool.and_eq_true]
  apply and_congr_right
  intro ok
  rw [(Compression.col_iff ..).mp ok,columns_out,diag_zero,Compression.col_out]

def walk (i : ℕ) (s m : Sixteen) : List Round → List F
  | [] => []
  | r :: rest => roundGates r s (schedule i m) ++ walk (i+1) (diagState r.diagonals) m rest

def finish (s : Sixteen) : List Round → Sixteen
  | [] => s
  | r :: rest => finish (diagState r.diagonals) rest

theorem walk_length (i : ℕ) (s m : Sixteen) (rs : List Round) :
    (walk i s m rs).length = rs.length * (8 * 524) := by
  induction rs generalizing i s with
  | nil => rfl
  | cons r rs ih =>
    rw [walk,List.length_append,round_length,ih,List.length_cons]
    omega

theorem walk_iff (i : ℕ) (s : Working) (m : Block) (rs : List Round) :
    zero (walk i (state s) (block m) rs) = true ↔
      rs = Compression.generate i rs.length s m := by
  induction rs generalizing i s with
  | nil => exact iff_of_true rfl rfl
  | cons r rs ih =>
    rw [walk,zero_append,Bool.and_eq_true,round_iff,Compression.Round.check_iff,
      List.length_cons,Compression.generate,List.cons.injEq]
    apply and_congr_right
    intro eq
    rw [eq]
    dsimp only
    rw [diagonals_out]
    exact ih _ _

theorem finish_generated (i n : ℕ) (s : Working) (m : Block) :
    finish (state s) (Compression.generate i n s m) = state (roundsFrom i n s m) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [Compression.generate,finish,roundsFrom]
    dsimp only
    rw [diagonals_out]
    exact ih _ _

end Ix.Cert.Akita.Binding.QromBridge.ClaimTrace
