import Cryptix.CertiFRI.P3.Goldilocks

/-!
# The quintic binomial extension of Goldilocks (`X^5 - 3`)

Stock Plonky3's `BinomialExtensionField<Goldilocks, 5>`: the quintic extension
`Goldilocks[X] / (X^5 - 3)` of order `p^5 = (2^64 - 2^32 + 1)^5 ≈ 2^320`,
together with the `FieldOps` and `ExtensionOps Goldilocks GoldilocksExt5`
instances required by `Cryptix.CertiFRI.Fri.verify` and Protocol `v7` / `v7-zk`.

An element is `c0 + c1 * X + c2 * X^2 + c3 * X^3 + c4 * X^4` in the basis
`(1, X, X^2, X^3, X^4)`, matching Plonky3's `as_basis_coefficients_slice` order.
Since `X^5 = 3`:

* **Multiplication** reduces `X^(5 + k) = 3 * X^k`.
* **Inversion** uses the Galois/Frobenius conjugates `σ_k(a)` where
  `σ_k(X) = ζ^k * X` and `ζ = 3^((p - 1) / 5) mod p = 0x0e736627a0aeb983` is a
  primitive 5th root of unity in `GF(p)`. Then
  `adjugate a = (σ_1 a * σ_2 a) * (σ_3 a * σ_4 a)` satisfies
  `a * adjugate a = embed (norm a)` identically, and `inv? a` fails closed with
  `none` when `norm a = 0` (iff `a = 0`).
* **Serialization** emits `c0, c1, c2, c3, c4` as 40 canonical little-endian
  bytes (`pushBytes`) and deserializes strictly canonically (`ofCanonical?`,
  rejecting any word `≥ p`).
-/

namespace Cryptix.CertiFRI.P3

/-- An element `c0 + c1 * X + c2 * X^2 + c3 * X^3 + c4 * X^4` of the quintic
binomial extension `Goldilocks[X] / (X^5 - 3)`. -/
structure GoldilocksExt5 where
  /-- The coordinate of `1`. -/
  c0 : Goldilocks
  /-- The coordinate of `X`. -/
  c1 : Goldilocks
  /-- The coordinate of `X^2`. -/
  c2 : Goldilocks
  /-- The coordinate of `X^3`. -/
  c3 : Goldilocks
  /-- The coordinate of `X^4`. -/
  c4 : Goldilocks
  deriving DecidableEq, Repr, Inhabited

namespace GoldilocksExt5

/-- The non-residue `W = 3` of `Goldilocks[X] / (X^5 - 3)`. -/
def w : Goldilocks := Goldilocks.ofNat 3

/-- Primitive 5th root of unity `ζ = 3^((p - 1) / 5) mod p` in Goldilocks. -/
def zeta1 : Goldilocks := Goldilocks.ofNat 1041288259238279555
/-- `ζ^2 mod p`. -/
def zeta2 : Goldilocks := Goldilocks.ofNat 15820824984080659046
/-- `ζ^3 mod p`. -/
def zeta3 : Goldilocks := Goldilocks.ofNat 211587555138949697
/-- `ζ^4 mod p`. -/
def zeta4 : Goldilocks := Goldilocks.ofNat 1373043270956696022

/-- The zero of the field. -/
protected def zero : GoldilocksExt5 :=
  ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- The one of the field. -/
protected def one : GoldilocksExt5 :=
  ⟨Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- Sum, coordinate by coordinate. -/
protected def add (a b : GoldilocksExt5) : GoldilocksExt5 :=
  ⟨a.c0.add b.c0, a.c1.add b.c1, a.c2.add b.c2, a.c3.add b.c3, a.c4.add b.c4⟩

/-- Difference, coordinate by coordinate. -/
protected def sub (a b : GoldilocksExt5) : GoldilocksExt5 :=
  ⟨a.c0.sub b.c0, a.c1.sub b.c1, a.c2.sub b.c2, a.c3.sub b.c3, a.c4.sub b.c4⟩

/-- Opposite, coordinate by coordinate. -/
protected def neg (a : GoldilocksExt5) : GoldilocksExt5 :=
  ⟨a.c0.neg, a.c1.neg, a.c2.neg, a.c3.neg, a.c4.neg⟩

/-- Product modulo `X^5 - 3`. -/
protected def mul (a b : GoldilocksExt5) : GoldilocksExt5 :=
  let s0 := a.c0.mul b.c0
  let s1 := (a.c0.mul b.c1).add (a.c1.mul b.c0)
  let s2 := ((a.c0.mul b.c2).add (a.c1.mul b.c1)).add (a.c2.mul b.c0)
  let s3 := (((a.c0.mul b.c3).add (a.c1.mul b.c2)).add (a.c2.mul b.c1)).add (a.c3.mul b.c0)
  let s4 := ((((a.c0.mul b.c4).add (a.c1.mul b.c3)).add (a.c2.mul b.c2)).add
    (a.c3.mul b.c1)).add (a.c4.mul b.c0)
  let s5 := (((a.c1.mul b.c4).add (a.c2.mul b.c3)).add (a.c3.mul b.c2)).add (a.c4.mul b.c1)
  let s6 := ((a.c2.mul b.c4).add (a.c3.mul b.c3)).add (a.c4.mul b.c2)
  let s7 := (a.c3.mul b.c4).add (a.c4.mul b.c3)
  let s8 := a.c4.mul b.c4
  ⟨s0.add (w.mul s5), s1.add (w.mul s6), s2.add (w.mul s7), s3.add (w.mul s8), s4⟩

/-- Frobenius automorphism `σ_1(a) = a^p`, mapping `X ↦ ζ * X`. -/
def frob1 (a : GoldilocksExt5) : GoldilocksExt5 :=
  ⟨a.c0, a.c1.mul zeta1, a.c2.mul zeta2, a.c3.mul zeta3, a.c4.mul zeta4⟩

/-- Second Frobenius power `σ_2(a) = a^(p^2)`, mapping `X ↦ ζ^2 * X`. -/
def frob2 (a : GoldilocksExt5) : GoldilocksExt5 :=
  ⟨a.c0, a.c1.mul zeta2, a.c2.mul zeta4, a.c3.mul zeta1, a.c4.mul zeta3⟩

/-- Third Frobenius power `σ_3(a) = a^(p^3)`, mapping `X ↦ ζ^3 * X`. -/
def frob3 (a : GoldilocksExt5) : GoldilocksExt5 :=
  ⟨a.c0, a.c1.mul zeta3, a.c2.mul zeta1, a.c3.mul zeta4, a.c4.mul zeta2⟩

/-- Fourth Frobenius power `σ_4(a) = a^(p^4)`, mapping `X ↦ ζ^4 * X`. -/
def frob4 (a : GoldilocksExt5) : GoldilocksExt5 :=
  ⟨a.c0, a.c1.mul zeta4, a.c2.mul zeta3, a.c3.mul zeta2, a.c4.mul zeta1⟩

/-- Galois adjugate `adj(a) = σ_1(a) * σ_2(a) * σ_3(a) * σ_4(a)`, satisfying
`a * adj(a) = embed (norm a)` identically. -/
def adjugate (a : GoldilocksExt5) : GoldilocksExt5 :=
  ((frob1 a).mul (frob2 a)).mul ((frob3 a).mul (frob4 a))

/-- Field norm `N(a) = (a * adjugate a).c0 ∈ GF(p)`. -/
def norm (a : GoldilocksExt5) : Goldilocks :=
  (a.mul (adjugate a)).c0

/-- Exact inverse via the Galois adjugate and norm, failing closed with `none`
when `norm a = 0` (iff `a = 0`). -/
def inv? (a : GoldilocksExt5) : Option GoldilocksExt5 :=
  let adj := adjugate a
  let n := (a.mul adj).c0
  if n == Goldilocks.zero then
    none
  else
    let invN := n.inv
    some ⟨adj.c0.mul invN, adj.c1.mul invN, adj.c2.mul invN, adj.c3.mul invN, adj.c4.mul invN⟩

/-- Inverse, mapping zero to zero (`(inv? a).getD 0`). -/
protected def inv (a : GoldilocksExt5) : GoldilocksExt5 :=
  (inv? a).getD GoldilocksExt5.zero

/-- Append the 40 canonical little-endian bytes of the element: `c0..c4` in order. -/
def pushBytes (bytes : ByteArray) (a : GoldilocksExt5) : ByteArray :=
  a.c4.pushBytes (a.c3.pushBytes (a.c2.pushBytes (a.c1.pushBytes (a.c0.pushBytes bytes))))

/-- Deserialize from five canonical `UInt64` words, rejecting any word `≥ p`. -/
def ofCanonical? (w0 w1 w2 w3 w4 : UInt64) : Option GoldilocksExt5 :=
  match Goldilocks.ofCanonical? w0, Goldilocks.ofCanonical? w1, Goldilocks.ofCanonical? w2,
        Goldilocks.ofCanonical? w3, Goldilocks.ofCanonical? w4 with
  | some c0, some c1, some c2, some c3, some c4 => some ⟨c0, c1, c2, c3, c4⟩
  | _, _, _, _, _ => none

/-- Deserialize from 40 canonical little-endian bytes at byte offset `off`,
failing closed if fewer than 40 bytes remain or any word is `≥ p`. -/
def ofBytesAt? (bytes : ByteArray) (off : Nat) : Option GoldilocksExt5 :=
  if off + 40 ≤ bytes.size then
    let word64 (base : Nat) : UInt64 :=
      let b (k : Nat) : UInt64 := (bytes.get! (base + k)).toUInt64
      b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
        (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)
    ofCanonical? (word64 off) (word64 (off + 8)) (word64 (off + 16))
      (word64 (off + 24)) (word64 (off + 32))
  else
    none

instance : FieldOps GoldilocksExt5 where
  zero := GoldilocksExt5.zero
  one := GoldilocksExt5.one
  add := GoldilocksExt5.add
  sub := GoldilocksExt5.sub
  mul := GoldilocksExt5.mul
  neg := GoldilocksExt5.neg
  inv := GoldilocksExt5.inv
  beq a b := decide (a = b)

/-- The embedding of the base field into the quintic extension. -/
def embed (a : Goldilocks) : GoldilocksExt5 :=
  ⟨a, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- The coordinates `c0..c4`, in Plonky3's `as_basis_coefficients_slice` order. -/
def toBasis (a : GoldilocksExt5) : Array Goldilocks :=
  #[a.c0, a.c1, a.c2, a.c3, a.c4]

/-- The element with coordinates `coords[0..4]`. Missing coordinates are zero
and coordinates past the fifth are ignored. -/
def ofBasis (coords : Array Goldilocks) : GoldilocksExt5 :=
  ⟨coords[0]?.getD Goldilocks.zero, coords[1]?.getD Goldilocks.zero,
   coords[2]?.getD Goldilocks.zero, coords[3]?.getD Goldilocks.zero,
   coords[4]?.getD Goldilocks.zero⟩

instance : ExtensionOps Goldilocks GoldilocksExt5 where
  degree := 5
  embed := embed
  toBasis := toBasis
  ofBasis := ofBasis

end GoldilocksExt5

end Cryptix.CertiFRI.P3
