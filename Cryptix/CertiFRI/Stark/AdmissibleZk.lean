import Cryptix.CertiFRI.Stark.Admissible
import Cryptix.CertiFRI.Stark.VerifierZk

/-!
# Executable checks for the hiding verifier

The hiding soundness theorems take the size hypotheses of
`Cryptix/CertiFRI/Stark/Admissible.lean` with two bounds of the hiding check in place of
the ordinary ones: the round of `ζ` reads the masked degree bound of the
circuits of the hiding check (`System.hidingView`), whose columns and masks have
twice the degree of a trace, and the cosets of a hiding proof, which are twice
as tall and carry the boundary mask and the randomizer. This file states them as
`Bool` checks:

* `Admissible.zetaDegreeMasked`, `zetaBoundZkMasked`, `cosetBoundZk`: the bounds
  of the round of `ζ` of the hiding check;
* `Admissible.constraintsNumericOkZk p d L B sys`: the constraint round, the
  round of `ζ` and the bounds below `p`, the size hypotheses of the constraint
  theorems;
* `Admissible.numericOkZk p d L B sys`: the same and the two lookup rounds, the
  size hypotheses of the lookup-balance theorems.

`CryptixProofs/CertiFRI/Exec/Stark/AdmissibleZkSound.lean` proves that these are the
bounds of the proofs and turns a `true` result into the hypotheses.
-/

namespace Cryptix.CertiFRI.Stark

namespace Admissible

variable {F D : Type}

/-- The degree bound of the masked check at `ζ`, for a trace domain of order
`n`, columns of degree at most `dcol` and a boundary term of degree at most
`dmask`: as `zetaDegree`, with the lookup constraints bounded by the degree
`n - 1 + dmask` of the injected boundary term. -/
def zetaDegreeMasked (c : Circuit F) (n dcol dmask : Nat) : Nat :=
  max ((max c.lookupGroupSize 1 + 1)
      * max (maxNodeDeg dcol (n - 1) c.graph.nodes) (max dcol (n - 1 + dmask)))
    (n * c.quotientDegree + dcol)

/-- The largest degree of the polynomial the masked check at `ζ` is about, over
the circuits of the hiding check and the supported trace heights: columns and
masks of degree at most `2 ^ (k + 1)` for a trace of `2 ^ k` rows. -/
def zetaBoundZkMasked (sys : System F D) : Nat :=
  (sys.hidingView.circuits.toList.map fun c =>
    ((List.range (sys.maxLogDegree + 1)).map fun k =>
      zetaDegreeMasked c (2 ^ k) (2 ^ (k + 1)) (2 ^ (k + 1))).foldr max 0).foldr max 0

/-- A bound on the number of points `ζ` that fall on a coset of a hiding proof:
at most `4 * circuits + 2` matrices, two excluded points per point of a coset,
and no coset larger than twice the largest supported trace, times the
blowup. -/
def cosetBoundZk (sys : System F D) : Nat :=
  8 * (sys.circuits.size + 1) * 2 ^ (sys.maxLogDegree + 1 + sys.fri.logBlowup)

/-- **The numeric check of the hiding constraint theorems**, over an extension
with `p ^ d` elements and Johnson balls of at most `L` tuples: the constraint
round (`L · (constraintBound − 1)` points) and the round of `ζ` of the hiding
check (`L · zetaBoundZkMasked + cosetBoundZk` points) within
`(3 / 4) / 2 ^ 128`, and every number the bounds allow below `p`. -/
def constraintsNumericOkZk (p d L : Nat) (B : BatchBounds) (sys : System F D) : Bool :=
  securityOk p d (L * (constraintBound sys d - 1)) &&
    securityOk p d (L * zetaBoundZkMasked sys + cosetBoundZk sys) &&
    decide (boundsMax sys B < p)

/-- **The numeric check of the hiding lookup-balance theorems**:
`constraintsNumericOkZk` and the two lookup rounds, `L · 2 · itemBound` and
`L · 2 · itemBound · lenBound` points, within `(3 / 4) / 2 ^ 128`. -/
def numericOkZk (p d L : Nat) (B : BatchBounds) (sys : System F D) : Bool :=
  constraintsNumericOkZk p d L B sys &&
    securityOk p d (L * (2 * itemBound sys B)) &&
    securityOk p d (L * (2 * itemBound sys B * lenBound sys B))

/-- What the numeric check of the hiding constraint theorems says. -/
theorem constraintsNumericOkZk_spec {p d L : Nat} {B : BatchBounds} {sys : System F D}
    (h : constraintsNumericOkZk p d L B sys = true) :
    4 * 2 ^ 128 * (L * (constraintBound sys d - 1)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤ 3 * p ^ d ∧
      boundsMax sys B < p := by
  simp only [constraintsNumericOkZk, securityOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- What the numeric check of the hiding lookup-balance theorems says. -/
theorem numericOkZk_spec {p d L : Nat} {B : BatchBounds} {sys : System F D}
    (h : numericOkZk p d L B sys = true) :
    4 * 2 ^ 128 * (L * (constraintBound sys d - 1)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * (2 * itemBound sys B)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * (2 * itemBound sys B * lenBound sys B)) ≤ 3 * p ^ d ∧
      boundsMax sys B < p := by
  simp only [numericOkZk, Bool.and_eq_true] at h
  obtain ⟨⟨hc, h0⟩, h1⟩ := h
  obtain ⟨hC, hZ, hp⟩ := constraintsNumericOkZk_spec hc
  simp only [securityOk, decide_eq_true_eq] at h0 h1
  exact ⟨hC, hZ, h0, h1, hp⟩

end Admissible

end Cryptix.CertiFRI.Stark
