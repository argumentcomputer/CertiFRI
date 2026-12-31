import Cryptix.CertiAkita.OuterBlake

/-!
# Wiring the 96 G operations in a BLAKE2b compression

Each group of four rows supplies a column or diagonal step. The previous
output words determine the inputs of the next step. The public block,
counter, last flag, initial state and feed-forward use the native codec.
-/

namespace Cryptix.CertiAkita.OuterBlake.Compression

open Cryptix.CertiBlake2b

abbrev Working := Cryptix.CertiBlake2b.State

structure Four where
  r0 : Row
  r1 : Row
  r2 : Row
  r3 : Row

structure Round where
  columns : Four
  diagonals : Four

def columns (s : Working) (m : Block) : Four :=
  ⟨witness s.v0 s.v4 s.v8 s.v12 m.m0 m.m1,
   witness s.v1 s.v5 s.v9 s.v13 m.m2 m.m3,
   witness s.v2 s.v6 s.v10 s.v14 m.m4 m.m5,
   witness s.v3 s.v7 s.v11 s.v15 m.m6 m.m7⟩

def diagonals (s : Working) (m : Block) : Four :=
  ⟨witness s.v0 s.v5 s.v10 s.v15 m.m8 m.m9,
   witness s.v1 s.v6 s.v11 s.v12 m.m10 m.m11,
   witness s.v2 s.v7 s.v8 s.v13 m.m12 m.m13,
   witness s.v3 s.v4 s.v9 s.v14 m.m14 m.m15⟩

def Four.colOK (t : Four) (s : Working) (m : Block) : Bool :=
  t.r0.check s.v0 s.v4 s.v8 s.v12 m.m0 m.m1 &&
  t.r1.check s.v1 s.v5 s.v9 s.v13 m.m2 m.m3 &&
  t.r2.check s.v2 s.v6 s.v10 s.v14 m.m4 m.m5 &&
  t.r3.check s.v3 s.v7 s.v11 s.v15 m.m6 m.m7

def Four.diagOK (t : Four) (s : Working) (m : Block) : Bool :=
  t.r0.check s.v0 s.v5 s.v10 s.v15 m.m8 m.m9 &&
  t.r1.check s.v1 s.v6 s.v11 s.v12 m.m10 m.m11 &&
  t.r2.check s.v2 s.v7 s.v8 s.v13 m.m12 m.m13 &&
  t.r3.check s.v3 s.v4 s.v9 s.v14 m.m14 m.m15

def Four.colOut (t : Four) : Working :=
  let (v0,v4,v8,v12) := t.r0.result
  let (v1,v5,v9,v13) := t.r1.result
  let (v2,v6,v10,v14) := t.r2.result
  let (v3,v7,v11,v15) := t.r3.result
  ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15⟩

def Four.diagOut (t : Four) : Working :=
  let (v0,v5,v10,v15) := t.r0.result
  let (v1,v6,v11,v12) := t.r1.result
  let (v2,v7,v8,v13) := t.r2.result
  let (v3,v4,v9,v14) := t.r3.result
  ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15⟩

def Round.check (t : Round) (i : Nat) (s : Working) (m : Block) : Bool :=
  let words := sigmaBlock i m
  t.columns.colOK s words && t.diagonals.diagOK t.columns.colOut words

def generate (i : Nat) : Nat → Working → Block → List Round
  | 0, _, _ => []
  | n+1, s, m =>
    let words := sigmaBlock i m
    ⟨columns s words, diagonals (roundCol s words) words⟩ ::
      generate (i+1) n (round i s m) m

def replay (i : Nat) : List Round → Working → Block → Option Working
  | [], s, _ => some s
  | t :: ts, s, m =>
    if t.check i s m then replay (i+1) ts t.diagonals.diagOut m else none

def trace (h : Digest64) (m : Block) (lo hi : UInt64) (last : Bool) :=
  generate 0 12 (initCompressState h lo hi last) m

def check (h : Digest64) (m : Block) (lo hi : UInt64) (last : Bool)
    (ts : List Round) (expected : Digest64) : Bool :=
  ts.length == 12 &&
    (replay 0 ts (initCompressState h lo hi last) m).any
      fun v => decide (finalizeCompress h v = expected)

theorem length (i n : Nat) (s : Working) (m : Block) :
    (generate i n s m).length = n := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih => rw [generate, List.length_cons, ih]

theorem trace_size (h : Digest64) (m : Block) (lo hi : UInt64) (last : Bool) :
    (trace h m lo hi last).length * 8 * 524 = 50304 := by
  rw [trace, length]

end Cryptix.CertiAkita.OuterBlake.Compression
