import Cryptix.CertiAkita.Fp128
import Cryptix.CertiFRI.P3.Goldilocks

/-!
# A Goldilocks multiplication row over fp128

Write `B = 2^32`. The Goldilocks order is `1 + B(B-1)`. Each
canonical word has two limbs, and each limb has two 16-bit lookup
cells. Incrementing the high limb detects the unique case where
the low limb must be zero. All expressions below have degree at most
two in the trace cells.

One row has four seven-cell words and a two-cell carry. Its 26 range
checks use the table `0..65535`. The other four cells satisfy Boolean
gates. The reference checker performs the lookups locally.
-/

namespace Cryptix.CertiAkita.OuterGoldilocks

open Fp128 Cryptix.CertiFRI.P3

abbrev p := Goldilocks.order
abbrev radix : Nat := 2^32
abbrev chunk : Nat := 2^16

def fp (n : Nat) : F := Fin.ofNat q n

/-- A 32-bit limb represented by two lookup cells in low-first order. -/
structure Limb where
  lo : F
  hi : F
  deriving Repr, DecidableEq

namespace Limb

def ofNat (n : Nat) : Limb := ⟨fp (n % chunk), fp (n / chunk)⟩

def value (x : Limb) : Nat := x.lo.val + chunk * x.hi.val

def pack (x : Limb) : F := x.lo + fp chunk * x.hi

def cells (x : Limb) : List F := [x.lo, x.hi]

end Limb

def inRange (x : F) : Bool := decide (x.val < chunk)

structure Word where
  lo : Limb
  hi : Limb
  next : Limb
  overflow : F
  deriving Repr, DecidableEq

namespace Word

def ofNat (n : Nat) : Word :=
  let top := n / radix
  ⟨Limb.ofNat (n % radix), Limb.ofNat top, Limb.ofNat ((top + 1) % radix),
    fp ((top + 1) / radix)⟩

def value (x : Word) : Nat := x.lo.value + radix * x.hi.value

def pack (x : Word) : F := x.lo.pack + fp radix * x.hi.pack

def cells (x : Word) : List F := x.lo.cells ++ x.hi.cells ++ x.next.cells

/-- The top limb overflows on increment exactly at B-1. In that case
only zero in the low limb is a canonical residue. -/
def gates (x : Word) : List F :=
  [x.overflow * (x.overflow - 1),
   x.overflow * x.lo.pack,
   (x.hi.pack + 1) - (x.next.pack + fp radix * x.overflow)]

def check (x : Word) : Bool := x.cells.all inRange && x.gates.all (· == 0)

end Word

structure Row where
  x : Word
  y : Word
  quotient : Word
  remainder : Word
  carry : Limb
  deriving Repr, DecidableEq

namespace Row

def cells (r : Row) : List F :=
  r.x.cells ++ r.y.cells ++ r.quotient.cells ++ r.remainder.cells ++ r.carry.cells

/-- Add B to the low product and one to the high reduction. The bias
makes the low carry unsigned without increasing its width. -/
def low (r : Row) : F :=
  (r.x.lo.pack * r.y.lo.pack + fp radix) -
    (r.quotient.lo.pack + r.remainder.lo.pack + fp radix * r.carry.pack)

def high (r : Row) : F :=
  (r.x.hi.pack * r.y.pack + r.x.lo.pack * r.y.hi.pack + r.carry.pack) -
    (r.quotient.hi.pack + fp (radix-1) * r.quotient.pack + r.remainder.hi.pack + 1)

def gates (r : Row) : List F :=
  r.x.gates ++ r.y.gates ++ r.quotient.gates ++ r.remainder.gates ++ [r.low, r.high]

theorem shape (r : Row) : r.cells.length = 26 ∧ r.gates.length = 14 := by
  simp [cells, Word.cells, Limb.cells, gates, Word.gates]

/-- A verifier checks only field gates and 16-bit range membership.
Natural-number division and remainder occur only in witness generation. -/
def check (r : Row) : Bool := r.cells.all inRange && r.gates.all (· == 0)

theorem check_iff (r : Row) :
    r.check = true ↔ r.x.check = true ∧ r.y.check = true ∧
      r.quotient.check = true ∧ r.remainder.check = true ∧ r.carry.cells.all inRange = true ∧
      r.low = 0 ∧ r.high = 0 := by
  simp only [check, cells, gates, Word.check, List.all_append, List.all_cons, List.all_nil,
    Bool.and_eq_true, beq_iff_eq]
  grind only

end Row

def carryNat (x y a b : Nat) : Nat :=
  (x % radix * (y % radix) + radix - (a % radix + b % radix)) / radix

/-- Generate the native multiplication output and its quotient witness. -/
def witness (x y : Goldilocks) : Row :=
  let a := x.toNat * y.toNat / p
  let b := (x * y).toNat
  ⟨Word.ofNat x.toNat, Word.ofNat y.toNat, Word.ofNat a, Word.ofNat b,
    Limb.ofNat (carryNat x.toNat y.toNat a b)⟩

end Cryptix.CertiAkita.OuterGoldilocks
