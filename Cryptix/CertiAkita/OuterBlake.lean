import Cryptix.CertiAkita.Fp128
import Cryptix.CertiBlake2b

/-!
# A BLAKE2b mixing operation over fp128

The six inputs are bit expansions of four state words and two message
words. A trace supplies every intermediate word and four two-bit carries.
All gates have degree at most two in these field cells. Rotation is a
fixed permutation of bit positions. No lookup table is required.

This component covers a single RFC 7693 G operation. A larger AIR must
connect the input bits to its state and message and wire the outputs to
the next operation.
-/

namespace Cryptix.CertiAkita.OuterBlake

open Fp128 Cryptix.CertiBlake2b

abbrev Word := Fin 64 → F
abbrev State := UInt64 × UInt64 × UInt64 × UInt64

def bit (b : Bool) : F := if b then 1 else 0

def word (x : UInt64) : Word := fun i => bit (x.toBitVec.getLsbD i.val)

def pack (x : Word) : F := (List.ofFn x).foldr (fun b n => b + 2*n) 0

def value (x : Word) : UInt64 := (pack x).val.toUInt64

def bitGate (b : F) : F := b * (b-1)

def bitGates (x : Word) : List F := List.ofFn fun i => bitGate (x i)

structure Addition where
  out : Word
  lo : F
  hi : F

/-- The carry out of the most significant bit can be 0, 1 or 2.
The packed equality excludes 3 on three 64-bit inputs. -/
def Addition.gates (z : Addition) (x y t : Word) : List F :=
  bitGates z.out ++ [bitGate z.lo, bitGate z.hi,
    (pack x + pack y + pack t) - (pack z.out + Fin.ofNat q (2^64) * (z.lo + 2*z.hi))]

def addition (x y t : UInt64) : Addition :=
  let carry := (x.toNat + y.toNat + t.toNat) / 2^64
  ⟨word (x+y+t), Fin.ofNat q (carry % 2), Fin.ofNat q (carry / 2)⟩

/-- On bits the polynomial `x+y−2xy` is XOR. Its output is already a
bit, so the rotated output needs no additional Boolean gate. -/
def xorGates (n : UInt64) (x y z : Word) : List F :=
  List.ofFn fun i : Fin 64 =>
    let j := Fin.ofNat 64 (i.val + n.toNat)
    z i - (x j + y j - 2 * x j * y j)

structure Half where
  a : Addition
  d : Word
  c : Addition
  b : Word

def Half.gates (s : Half) (rd rb : UInt64) (a b c d x : Word) : List F :=
  s.a.gates a b x ++ xorGates rd d s.a.out s.d ++ s.c.gates c s.d (word 0) ++
    xorGates rb b s.c.out s.b

def half (rd rb a b c d x : UInt64) : Half :=
  let d' := rotR64 (d ^^^ (a+b+x)) rd
  ⟨addition a b x, word d', addition c d' 0, word (rotR64 (b ^^^ (c+d')) rb)⟩

def Half.result (s : Half) : State := (value s.a.out, value s.b, value s.c.out, value s.d)

structure Row where
  first : Half
  second : Half

/-- The second half reads the exact output cells of the first. -/
def Row.gates (r : Row) (a b c d x y : Word) : List F :=
  r.first.gates 32 24 a b c d x ++
    r.second.gates 16 63 r.first.a.out r.first.b r.first.c.out r.first.d y

def Row.check (r : Row) (a b c d x y : UInt64) : Bool :=
  (r.gates (word a) (word b) (word c) (word d) (word x) (word y)).all (· == 0)

def Row.result (r : Row) : State := r.second.result

def witness (a b c d x y : UInt64) : Row :=
  let first := half 32 24 a b c d x
  let (a', b', c', d') := first.result
  ⟨first, half 16 63 a' b' c' d' y⟩

/-- Four packed sums with 67 equations each, and four 64-bit XORs. -/
theorem Row.shape (r : Row) (a b c d x y : Word) : (r.gates a b c d x y).length = 524 := by
  simp only [gates, Half.gates, Addition.gates, bitGates, xorGates,
    List.length_append, List.length_ofFn, List.length_cons, List.length_nil]

end Cryptix.CertiAkita.OuterBlake
