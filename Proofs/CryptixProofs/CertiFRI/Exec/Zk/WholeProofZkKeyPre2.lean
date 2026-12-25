import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkKeyData

/-!
# The opened fixed traces of a key, inactive circuits included

The fixed commitment holds the fixed traces of every circuit that has one, active or not. The
prover opens the fixed trace of an inactive circuit at `ζ` alone, and the opening is the value at
`ζ` of the committed polynomial: the interpolant of the trace on its own domain of
`preprocessedHeight` rows. So the opened row of an inactive circuit is not a row of zeros but
the values at `ζ` of these interpolants (`preRows2`); for an active circuit it is the row of
`preRows`, the values of its fixed interpolants at `ζ` and `g ζ` (`preRows2_active`).

With these openings the DEEP term of an inactive fixed column is `deepQuot f ζ` of its
interpolant `f`, a polynomial, as for the active ones.

* `inactFixed pk fvi ci j`: the interpolant of fixed column `j` of circuit `ci` from the values
  `fvi ci j`, on the domain of `2 ^ log₂ preprocessedHeight` rows;
* `keyPre2 pk fv fvi`: the opened fixed traces; their sizes do not depend on the challenges
  (`keyPre2_fixed`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Polynomial

section Data

variable (pk : ProvingKey)

/-- The log height of the fixed trace of circuit `ci`. -/
def preLog (ci : ℕ) : ℕ := Nat.log2 (pk.pub.sys.circuits.getD ci default).preprocessedHeight

/-- The interpolant of fixed column `j` of circuit `ci` on the domain of its fixed trace, from
the values `fvi ci j`. -/
noncomputable def inactFixed (fvi : ℕ → ℕ → ℕ → GoldilocksField) (ci j : ℕ) :
    GoldilocksField[X] :=
  domInterp (preLog pk ci) (fvi ci j)

/-- The rows of the opened fixed trace of circuit `ci` at `ζ`: those of `preRows` for an active
circuit, the values at `ζ` of the interpolants of its fixed columns for an inactive one. -/
noncomputable def preRows2 (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField)
    (fvi : ℕ → ℕ → ℕ → GoldilocksField) (ci : ℕ) (ζ : Fp3Model) : Array (Array Ext) :=
  let pw := (pk.pub.sys.circuits.getD ci default).preprocessedWidth
  if (activeIndices pk.pub.active).idxOf ci < nOf pk ∧ pk.pub.active.getD ci false = true then
    preRows pk fv ci ζ
  else #[Array.ofFn fun j : Fin pw => eOf (aeval ζ (inactFixed pk fvi ci j))]

theorem preRows2_active (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField)
    (fvi : ℕ → ℕ → ℕ → GoldilocksField) {ci : ℕ}
    (h : (activeIndices pk.pub.active).idxOf ci < nOf pk ∧ pk.pub.active.getD ci false = true)
    (ζ : Fp3Model) : preRows2 pk fv fvi ci ζ = preRows pk fv ci ζ := by
  unfold preRows2
  rw [ite_eq_left h]

/-- **The opened fixed traces of a key**, inactive circuits included, at the challenges `ch`. -/
noncomputable def keyPre2 (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField)
    (fvi : ℕ → ℕ → ℕ → GoldilocksField) (ch : StarkChal) : Array (Array (Array Ext)) :=
  ((preSlots pk).map fun ci => preRows2 pk fv fvi ci (GoldilocksExt3.toModel ch.zeta)).toArray

theorem sizes_preRows2 (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField)
    (fvi : ℕ → ℕ → ℕ → GoldilocksField) (ci : ℕ) (ζ ζ' : Fp3Model) :
    (preRows2 pk fv fvi ci ζ).map Array.size = (preRows2 pk fv fvi ci ζ').map Array.size := by
  unfold preRows2
  split
  · exact sizes_preRows pk fv ci ζ ζ'
  · simp

theorem keyPre2_fixed (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField)
    (fvi : ℕ → ℕ → ℕ → GoldilocksField) : PreFixed (keyPre2 pk fv fvi) := by
  intro ch
  simp only [keyPre2, List.map_toArray, List.map_map]
  congr 1
  refine List.map_congr_left fun ci _ => ?_
  exact sizes_preRows2 pk fv fvi ci _ _

end Data

end Cryptix.CertiFRI.Zk.WholeProof
