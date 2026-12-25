import Cryptix.CertiFRI.P3.Goldilocks

/-!
# The sextic binomial extension of Goldilocks (`X^6 - 7`)

`Goldilocks[X] / (X^6 - 7)` of order `p^6 = (2^64 - 2^32 + 1)^6 ≈ 2^384`,
matching Rust `multi_stark::p3_adapter::fp6::ExtVal6` bit-for-bit.
`7` is a primitive root of `GF(p)^*`, so `X^6 - 7` is strictly irreducible.
-/

namespace Cryptix.CertiFRI.P3

/-- An element `c0 + c1*X + c2*X^2 + c3*X^3 + c4*X^4 + c5*X^5` of `Fp[X] / (X^6 - 7)`. -/
structure GoldilocksExt6 where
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
  /-- The coordinate of `X^5`. -/
  c5 : Goldilocks
  deriving DecidableEq, Repr, Inhabited

namespace GoldilocksExt6

/-- The non-residue `W = 7` of `Goldilocks[X] / (X^6 - 7)`. -/
def w : Goldilocks := Goldilocks.ofNat 7

/-- Primitive 6th root of unity `ζ = 7^((p - 1) / 6) mod p = 0xfffffffe00000002`. -/
def zeta6 : Goldilocks := Goldilocks.ofNat 0xfffffffe00000002

/-- The zero element. -/
protected def zero : GoldilocksExt6 :=
  ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.zero,
   Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- The multiplicative identity. -/
protected def one : GoldilocksExt6 :=
  ⟨Goldilocks.one, Goldilocks.zero, Goldilocks.zero,
   Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- Sum, coordinate by coordinate. -/
protected def add (a b : GoldilocksExt6) : GoldilocksExt6 :=
  ⟨a.c0.add b.c0, a.c1.add b.c1, a.c2.add b.c2,
   a.c3.add b.c3, a.c4.add b.c4, a.c5.add b.c5⟩

/-- Difference, coordinate by coordinate. -/
protected def sub (a b : GoldilocksExt6) : GoldilocksExt6 :=
  ⟨a.c0.sub b.c0, a.c1.sub b.c1, a.c2.sub b.c2,
   a.c3.sub b.c3, a.c4.sub b.c4, a.c5.sub b.c5⟩

/-- Opposite, coordinate by coordinate. -/
protected def neg (a : GoldilocksExt6) : GoldilocksExt6 :=
  ⟨a.c0.neg, a.c1.neg, a.c2.neg, a.c3.neg, a.c4.neg, a.c5.neg⟩

/-- Product modulo `X^6 - 7`. -/
protected def mul (a b : GoldilocksExt6) : GoldilocksExt6 :=
  let s0 := a.c0.mul b.c0
  let s1 := (a.c0.mul b.c1).add (a.c1.mul b.c0)
  let s2 := ((a.c0.mul b.c2).add (a.c1.mul b.c1)).add (a.c2.mul b.c0)
  let s3 := (((a.c0.mul b.c3).add (a.c1.mul b.c2)).add (a.c2.mul b.c1)).add (a.c3.mul b.c0)
  let s4 := ((((a.c0.mul b.c4).add (a.c1.mul b.c3)).add (a.c2.mul b.c2)).add (a.c3.mul b.c1)).add (a.c4.mul b.c0)
  let s5 := (((((a.c0.mul b.c5).add (a.c1.mul b.c4)).add (a.c2.mul b.c3)).add (a.c3.mul b.c2)).add (a.c4.mul b.c1)).add (a.c5.mul b.c0)
  let s6 := ((((a.c1.mul b.c5).add (a.c2.mul b.c4)).add (a.c3.mul b.c3)).add (a.c4.mul b.c2)).add (a.c5.mul b.c1)
  let s7 := (((a.c2.mul b.c5).add (a.c3.mul b.c4)).add (a.c4.mul b.c3)).add (a.c5.mul b.c2)
  let s8 := ((a.c3.mul b.c5).add (a.c4.mul b.c4)).add (a.c5.mul b.c3)
  let s9 := (a.c4.mul b.c5).add (a.c5.mul b.c4)
  let s10 := a.c5.mul b.c5
  ⟨s0.add (w.mul s6), s1.add (w.mul s7), s2.add (w.mul s8),
   s3.add (w.mul s9), s4.add (w.mul s10), s5⟩

/-- Scalar multiplication by `s ∈ GF(p)`. -/
def scale (s : Goldilocks) (a : GoldilocksExt6) : GoldilocksExt6 :=
  ⟨s.mul a.c0, s.mul a.c1, s.mul a.c2, s.mul a.c3, s.mul a.c4, s.mul a.c5⟩

/-- Frobenius power `σ_k(a) = a^(p^k)`, mapping `X ↦ ζ^k * X`. -/
def frobPow (k : Nat) (a : GoldilocksExt6) : GoldilocksExt6 :=
  let z := (List.range k).foldl (fun acc _ => acc.mul zeta6) Goldilocks.one
  let z2 := z.mul z
  let z3 := z2.mul z
  let z4 := z3.mul z
  let z5 := z4.mul z
  ⟨a.c0, z.mul a.c1, z2.mul a.c2, z3.mul a.c3, z4.mul a.c4, z5.mul a.c5⟩

/-- Exact inverse via Galois adjugate and norm, returning `none` iff `norm a = 0`. -/
def inv? (a : GoldilocksExt6) : Option GoldilocksExt6 :=
  let adj := ((frobPow 1 a).mul (frobPow 2 a)).mul
    (((frobPow 3 a).mul (frobPow 4 a)).mul (frobPow 5 a))
  let n := (a.mul adj).c0
  if n == Goldilocks.zero then
    none
  else
    some (scale n.inv adj)

/-- Inverse, mapping zero to zero. -/
protected def inv (a : GoldilocksExt6) : GoldilocksExt6 :=
  (inv? a).getD GoldilocksExt6.zero

/-- Append 48 canonical little-endian bytes (`c0..c5`). -/
def pushBytes (bytes : ByteArray) (a : GoldilocksExt6) : ByteArray :=
  a.c5.pushBytes (a.c4.pushBytes (a.c3.pushBytes (a.c2.pushBytes (a.c1.pushBytes (a.c0.pushBytes bytes)))))

end GoldilocksExt6

end Cryptix.CertiFRI.P3
