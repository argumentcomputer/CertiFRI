import Cryptix.CertiFRI.Stark.AdmissibleZk
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonMaskedZk

/-!
# What the hiding checks of `Cryptix/CertiFRI/Stark/AdmissibleZk.lean` prove

The executable bounds of the round of `ζ` of the hiding check are those of the proofs
(`Admissible.zetaDegreeMasked_eq`, `zetaBoundZkMasked_eq`, `cosetBoundZk_eq`, by definition), and
a `true` result of the hiding numeric checks gives the size hypotheses of the hiding soundness
theorems:

* `Admissible.constraintsNumericOkZk_sound`: `hC`, `hZ` and the bound below the characteristic
  (`hNp`) of the constraint theorems;
* `Admissible.numericOkZk_sound`: the same and `hB`, `hG` of the lookup-balance theorems.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model

variable {F D : Type}

theorem _root_.Cryptix.CertiFRI.Stark.Admissible.zetaDegreeMasked_eq (c : Circuit F) (n dcol dmask : ℕ) :
    Admissible.zetaDegreeMasked c n dcol dmask = zetaDegreeMasked c n dcol dmask :=
  rfl

theorem _root_.Cryptix.CertiFRI.Stark.Admissible.zetaBoundZkMasked_eq [FieldOps F] [TwoAdicOps F]
    (sys : System F D) :
    Admissible.zetaBoundZkMasked sys = zetaBoundZkMasked sys :=
  rfl

theorem _root_.Cryptix.CertiFRI.Stark.Admissible.cosetBoundZk_eq (sys : System F D) :
    Admissible.cosetBoundZk sys = cosetBoundZk sys :=
  rfl

/-- **What the numeric check of the hiding constraint theorems says**: the size hypotheses `hC`
and `hZ` of the hiding instances, and the bound below the characteristic. -/
theorem _root_.Cryptix.CertiFRI.Stark.Admissible.constraintsNumericOkZk_sound [FieldOps F] [TwoAdicOps F]
    {p d L : ℕ}
    {B : BatchBounds} {sys : System F D}
    (h : Admissible.constraintsNumericOkZk p d L B sys = true) :
    4 * 2 ^ 128 * (L * (constraintBound sys d - 1)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤ 3 * p ^ d ∧
      Admissible.boundsMax sys B < p := by
  obtain ⟨hC, hZ, hp⟩ := Admissible.constraintsNumericOkZk_spec h
  rw [Admissible.constraintBound_eq] at hC
  rw [Admissible.zetaBoundZkMasked_eq, Admissible.cosetBoundZk_eq] at hZ
  exact ⟨hC, hZ, hp⟩

/-- **What the numeric check of the hiding lookup-balance theorems says**: the size hypotheses
`hC`, `hZ`, `hB` and `hG` of the hiding instances, and the bound below the characteristic. -/
theorem _root_.Cryptix.CertiFRI.Stark.Admissible.numericOkZk_sound [FieldOps F] [TwoAdicOps F]
    {p d L : ℕ}
    {B : BatchBounds}
    {sys : System F D} (h : Admissible.numericOkZk p d L B sys = true) :
    4 * 2 ^ 128 * (L * (constraintBound sys d - 1)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * (2 * itemBound sys B.toBounds)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * (2 * itemBound sys B.toBounds * lenBound sys B.toBounds)) ≤
        3 * p ^ d ∧
      Admissible.boundsMax sys B < p := by
  obtain ⟨hC, hZ, h0, h1, hp⟩ := Admissible.numericOkZk_spec h
  rw [Admissible.constraintBound_eq] at hC
  rw [Admissible.zetaBoundZkMasked_eq, Admissible.cosetBoundZk_eq] at hZ
  rw [Admissible.itemBound_eq] at h0
  rw [Admissible.itemBound_eq, Admissible.lenBound_eq] at h1
  exact ⟨hC, hZ, h0, h1, hp⟩

end Cryptix.CertiFRI.Exec.Stark
