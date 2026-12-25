import CryptixProofs.CertiFRI.Exec.Zk.HidingKeyShape
import CryptixProofs.CertiFRI.P3.DecodeZk

/-!
# Rows of codewords and values read off a view

The committed matrices of the hiding prover are low-degree extensions: row `r` of a matrix
on FRI level `j` of a first domain of log size `nLog` holds the values of its columns at the
point `rowPoint nLog j r`, the point the verifier reads at that level for every query index
`index` with `index >>> j = r` (`rowPoint_shift`, `DecodeZk.ldePoint`). A view gives the
values of a polynomial at the points `xs` of a layer; `readAt` reads the value at a point off
such a list, and gives the polynomial's value at every point of the list (`readAt_eval`).

* `gOf`, `eOf`: the Goldilocks element and the extension element of a model value; the
  identities below hold in the model and are carried to the wire values by these maps;
* `ldeRow`, `ldeRow_shift`: a row of the extension of a list of polynomials, at a query index;
* `readAt`, `readAt_eval`, `readRow_eq_ldeRow`: a row read off the view at a query point is
  the row of the extension;
* `shiftRight_rowsAt_inputIdx`: the row of a matrix the input opening reads at a query index
  is the query index shifted by the level of the matrix.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Polynomial

/-- The Goldilocks element of a value of the model field. -/
def gOf (x : GoldilocksField) : Goldilocks := Goldilocks.ofNat x.val

/-- The extension element of a value of the model extension. -/
def eOf (a : Fp3Model) : GoldilocksExt3 := ⟨gOf a.c0, gOf a.c1, gOf a.c2⟩

/-- The point of row `r` of a matrix on FRI level `j` of a first domain of log size `nLog`. -/
noncomputable def rowPoint (nLog j r : ℕ) : GoldilocksField :=
  Goldilocks.toZMod (TwoAdicOps.cosetShift * Fri.domainPoint (F := Goldilocks) nLog j r)

/-- The verifier reads query `index` at level `j` at the point of row `index >>> j`. -/
theorem rowPoint_shift (nLog j index : ℕ) :
    rowPoint nLog j (index >>> j) = DecodeZk.ldePoint nLog j index :=
  rfl

/-- Row `r` of the extension of the polynomials `fs` on a matrix of log height `hgt`. -/
noncomputable def ldeRow (nLog hgt : ℕ) (fs : List GoldilocksField[X]) (r : ℕ) :
    Array Goldilocks :=
  (fs.map fun f => gOf (f.eval (rowPoint nLog (nLog - hgt) r))).toArray

theorem ldeRow_shift (nLog hgt : ℕ) (fs : List GoldilocksField[X]) (index : ℕ) :
    ldeRow nLog hgt fs (index >>> (nLog - hgt)) =
      (fs.map fun f => gOf (f.eval (DecodeZk.ldePoint nLog (nLog - hgt) index))).toArray :=
  rfl

/-- The value at `p` of a list of values at the points `xs`; the default off the list. -/
noncomputable def readAt {m : ℕ} {α : Type} [Inhabited α] (xs : Fin m → GoldilocksField)
    (vals : Fin m → α) (p : GoldilocksField) : α := by
  classical
  exact if h : ∃ ℓ, xs ℓ = p then vals (Classical.choose h) else default

/-- **The value read at a listed point** is the value there. -/
theorem readAt_eval {m : ℕ} {α : Type} [Inhabited α] (xs : Fin m → GoldilocksField)
    (g : GoldilocksField → α) {p : GoldilocksField} (hp : ∃ ℓ, xs ℓ = p) :
    readAt xs (fun ℓ => g (xs ℓ)) p = g p := by
  unfold readAt
  split
  · next h => exact congrArg g (Classical.choose_spec h)
  · next h => exact absurd hp h

/-- **A row read off the view at a listed point is the row of the extension.** -/
theorem readRow_eq_ldeRow {ι : Type} {m : ℕ} (xs : Fin m → GoldilocksField) (nLog hgt r : ℕ)
    (cols : List ι) (f : ι → GoldilocksField[X])
    (hp : ∃ ℓ, xs ℓ = rowPoint nLog (nLog - hgt) r) :
    (cols.map fun i => gOf (readAt xs (fun ℓ => (f i).eval (xs ℓ))
        (rowPoint nLog (nLog - hgt) r))).toArray =
      ldeRow nLog hgt (cols.map f) r := by
  unfold ldeRow
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact congrArg gOf (readAt_eval xs (fun x => (f i).eval x) hp)

/-- The row the input opening reads off a matrix of log height `hgt` in a batch of height
`top`, at a query index into a first domain of log size `nLog`. -/
theorem shiftRight_rowsAt_inputIdx (index nLog top hgt : ℕ) (h1 : hgt ≤ top)
    (h2 : top ≤ nLog) :
    index >>> (nLog - top) >>> (top - hgt) = index >>> (nLog - hgt) := by
  rw [← Nat.shiftRight_add]
  congr 1
  omega

end Cryptix.CertiFRI.Zk.WholeProof
