import Cryptix.CertiAkita.Fp128Challenges
import Cryptix.CertiAkita.Fp128Fold
import Cryptix.CertiAkita.AirGrid

/-!
# Bounded fp128_dense packing responses

The root response has 52 columns of 512 coefficients. Eight polynomials
each have 31 signed units and 10 signed doubles. For input digits in
[-512,511] a coefficient has magnitude at most 8 · (31 + 2·10) · 512.

Add the cap to the signed representative and pack eight 19-bit values
in 19 little-endian bytes. Sparse mode writes one tag before each column.
Zero means an omitted zero column. One means a nonzero column with its
1,216-byte body. These local formats are separate from the Rust v8 wire.
-/

namespace Cryptix.CertiAkita.Fp128.QuadraticResponse

abbrev Challenges := Vector (Vector F 64) 8
abbrev Column := Vector F 512
abbrev Response := Vector Column 52
abbrev cap : Nat := 208896
abbrev radix : Nat := 524288
abbrev columnSize : Nat := 1216
abbrev byteSize : Nat := 63232
abbrev sparseMax : Nat := 63284

def polys (c : Challenges) (i : Fin 8) : Poly q 64 := (c.get i).get

def response (g : OuterAir.Grid) (c : Challenges) : Response := packedResponse g (polys c)

def Within (bound : Nat) (x : F) : Prop := x.val ≤ bound ∨ q ≤ x.val + bound

def Small (x : Column) : Prop := ∀ k, Within cap (x.get k)

def Bounded (z : Response) : Prop := ∀ j, Small (z.get j)

def columnCheck (x : Column) := x.all (fun a => decide (a.val ≤ cap ∨ q ≤ a.val + cap))

def check (z : Response) := z.all columnCheck

def empty (x : Column) := x.all (· == 0)

def zero : Column := Vector.replicate 512 0

def code (x : F) : Nat := (x.val + cap) % q

def ofCode (k : Nat) : F := Fin.ofNat q (k + q - cap)

def group (x : Column) (j : Fin 64) (i : Nat) : Nat :=
  if h : i < 8 then code (x.get ⟨8*j.val+i, by omega⟩) else 0

def pack (x : Column) : Vector Nat 64 :=
  Vector.ofFn (fun j => Poly.Packed.pack radix 8 (group x j))

def columnBytes (x : Column) : ByteArray :=
  let words := pack x
  ⟨Array.ofFn (fun i : Fin columnSize =>
    UInt8.ofNat (words.get ⟨i.val/19, by unfold columnSize at *; omega⟩ / 256^(i.val%19)))⟩

/-- Make the bounds check explicit so the executable needs no partial
indexing dictionary or its panic formatter. Truncated limbs still read
as zero here. The outer column parser rejects missing bytes. -/
def word (b : ByteArray) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if h : start < b.size then b[start].toNat else 0) +
      256 * word b (start+1) n

theorem word_eq (b : ByteArray) (start n : Nat) :
    word b start n = Sparse.word b start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [word,Sparse.word,ih]
    by_cases h : start < b.size
    · rw [dite_eq_left h,getElem?_pos b start h]; rfl
    · rw [dite_eq_right h,getElem?_neg b start h]; rfl

def unpack (b : ByteArray) : Column :=
  let words : Vector Nat 64 := Vector.ofFn (fun j => word b (19*j.val) 19)
  Vector.ofFn fun k =>
    ofCode (words.get ⟨k.val/8, by omega⟩ / radix^(k.val%8) % radix)

def head (sparse : Bool) (x : Column) : ByteArray :=
  if sparse then
    if empty x then ⟨#[0]⟩ else ⟨#[1]⟩ ++ columnBytes x
  else columnBytes x

def write (sparse : Bool) : List Column → ByteArray
  | [] => .empty
  | x :: xs => head sparse x ++ write sparse xs

def encode (z : Response) := write false z.toList
def sparseEncode (z : Response) := write true z.toList

def encode? (z : Response) : Option ByteArray :=
  if check z then some (encode z) else none

def sparseEncode? (z : Response) : Option ByteArray :=
  if check z then some (sparseEncode z) else none

def takeBody? (sparse : Bool) (b : ByteArray) : Option (Column × ByteArray) := do
  if b.size < columnSize then return ← none
  let x := unpack (b.extract 0 columnSize)
  if columnCheck x && !(sparse && empty x) then
    return (x, b.extract columnSize b.size)
  else none

def readHead? (sparse : Bool) (b : ByteArray) : Option (Column × ByteArray) := do
  if sparse then
    let tag ← b[0]?
    let rest := b.extract 1 b.size
    if tag == 0 then return (zero, rest)
    if tag == 1 then takeBody? true rest else none
  else takeBody? false b

def read? (sparse : Bool) : Nat → ByteArray → Option (List Column)
  | 0, b => if b.size = 0 then some [] else none
  | n+1, b => do
    let (x,rest) ← readHead? sparse b
    let xs ← read? sparse n rest
    return x :: xs

def parse? (sparse : Bool) (b : ByteArray) : Option Response := do
  let xs ← read? sparse 52 b
  if h : xs.length = 52 then return ⟨xs.toArray, by simpa⟩ else none

def decode? (b : ByteArray) : Option Response :=
  if b.size = byteSize then parse? false b else none

def sparseDecode? (b : ByteArray) : Option Response :=
  if 52 ≤ b.size ∧ b.size ≤ sparseMax then parse? true b else none

theorem columnCheck_iff (x : Column) : columnCheck x = true ↔ Small x := by
  simp only [columnCheck, Small, Within, Vector.all_eq_true, Fin.forall_iff, decide_eq_true_eq]
  rfl

theorem check_iff (z : Response) : check z = true ↔ Bounded z := by
  simp only [check, Bounded, Vector.all_eq_true, Fin.forall_iff, columnCheck_iff]
  rfl

end Cryptix.CertiAkita.Fp128.QuadraticResponse
