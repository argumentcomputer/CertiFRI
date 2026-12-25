import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonestDegTight
import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeightsPer

/-!
# The numerators fit the quotient, with per-circuit widths and slices

The per-circuit form of `numDegOk_of_tight`: circuit `c` has `w c` columns and `S c` quotient
slices, and its numerator, with blinded columns of degree `< 2 N`, selectors of degree `N - 1`
and masks of the mask layer, has degree below `(S c + 1) · N` whenever the constraint-by-
constraint bound `numBoundDeg` is.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Polynomial

variable {n R P : ℕ} {w S : Fin n → ℕ}

/-- **The circuit of a shape with per-circuit numerators**, circuit `c` reading `w c`
columns. -/
noncomputable def HShape.circuitPer (sh : HShape n R)
    (Num : (c : Fin n) → (Fin P → Fp3Model) →
      MvPolynomial ((Fin (w c) ⊕ Fin (w c)) ⊕ (Fin P × Fin 3)) Fp3Model[X]) :
    HidingHeightsPer.HCircuitPer GoldilocksField Fp3Model 3 n w S P R where
  N h := 2 ^ sh.logN h
  g h := twoAdicGen (sh.logN h)
  lay := sh.lay
  lm := sh.lm
  Den c := X ^ (2 ^ sh.logN (sh.lay c)) - C 1
  Num := Num
  basis := fp3Basis

/-- The constraint data of a batch whose circuit `c` has `w c` columns. -/
structure NumDataPer (n : ℕ) (w : Fin n → ℕ) where
  circ : Fin n → Circuit Goldilocks
  k : Fin n → ℕ
  cl : (c : Fin n) → ColLayout (w c)
  fixed : Fin n → ℕ → Fp3Model[X]

/-- The numerators of the batch at the challenges `β`, `γ`, `α` and the entering sum `acc0`. -/
noncomputable def numAtOfPer (D : NumDataPer n w) (β γ α acc0 : Fp3Model) :
    (c : Fin n) → (Fin P → Fp3Model) →
      MvPolynomial ((Fin (w c) ⊕ Fin (w c)) ⊕ (Fin P × Fin 3)) Fp3Model[X] :=
  fun c A => numOf (D.circ c) (D.k c) c.val n (D.cl c) (D.fixed c) β γ α acc0 A

/-- The numerator of every circuit, on columns of degree `< 2 N` and masks of the mask layer,
has degree below `(S c + 1) · N`. -/
def NumDegOkPer (C : HidingHeightsPer.HCircuitPer GoldilocksField Fp3Model 3 n w S P R) :
    Prop :=
  ∀ (c : Fin n) (A : Fin P → Fp3Model) (f : Fin (w c) → GoldilocksField[X])
    (U : Fin P × Fin 3 → GoldilocksField[X]),
    (∀ i, (f i).natDegree < 2 * C.N (C.lay c)) → (∀ l, (U l).natDegree < 2 * C.N C.lm) →
      (HidingMulti.numPolyM (C.g (C.lay c)) (C.Num c A) f U).natDegree <
        (S c + 1) * C.N (C.lay c)

/-- **The numerators fit the quotient**, circuit by circuit: the bound `numBoundDeg` of
circuit `c` of log height `k` below `(S c + 1) · 2 ^ k`, and the fixed columns of degree below
twice the trace height. -/
theorem numDegOk_of_tight_per (sh : HShape n R) (D : NumDataPer n w)
    (hk : ∀ c, D.k c = sh.logN (sh.lay c))
    (hfix : ∀ c j, (D.fixed c j).natDegree ≤ 2 * 2 ^ D.k c - 1)
    (hb : ∀ c, numBoundDeg (2 * 2 ^ D.k c - 1) (2 ^ D.k c - 1) (2 * 2 ^ sh.logN sh.lm - 1)
      (D.circ c) < (S c + 1) * 2 ^ D.k c)
    (β γ α acc0 : Fp3Model) :
    NumDegOkPer (sh.circuitPer (S := S) (numAtOfPer (P := P) D β γ α acc0)) := by
  intro c A f U hf hU
  have hN : (sh.circuitPer (S := S) (numAtOfPer (P := P) D β γ α acc0)).N
      ((sh.circuitPer (S := S) (numAtOfPer (P := P) D β γ α acc0)).lay c) = 2 ^ D.k c := by
    rw [hk c]; rfl
  rw [hN] at hf ⊢
  have hlm : (sh.circuitPer (S := S) (numAtOfPer (P := P) D β γ α acc0)).N
      (sh.circuitPer (S := S) (numAtOfPer (P := P) D β γ α acc0)).lm = 2 ^ sh.logN sh.lm := rfl
  rw [hlm] at hU
  have hg : (sh.circuitPer (S := S) (numAtOfPer (P := P) D β γ α acc0)).g
      ((sh.circuitPer (S := S) (numAtOfPer (P := P) D β γ α acc0)).lay c) =
        twoAdicGen (D.k c) := by
    rw [hk c]; rfl
  rw [hg]
  exact (natDegree_numPolyM_numOf_le_tight _ _ _ (D.circ c) (D.k c) c.val n (D.cl c)
    (D.fixed c) β γ α acc0 A (fun i => Nat.le_sub_one_of_lt (hf i)) (hfix c)
    (fun l => Nat.le_sub_one_of_lt (hU l))).trans_lt (hb c)

end Cryptix.CertiFRI.Zk.WholeProof
