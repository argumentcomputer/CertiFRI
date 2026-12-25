import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfNum
import CryptixProofs.CertiFRI.Exec.Zk.HidingKeyShapePer
import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeightsPerMask

/-!
# The shipped reading of the masks, per-circuit widths

`readsOnly_numOf` of `HidingAlgOfNum.lean` for the per-circuit circuit of a shape: circuit `c`,
on its own `w c` columns laid out by `cl c`, has the numerator `numOf` at position `c`, which
reads only the masks `c` and `c - 1` (`MaskFloor.rdAdj`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Zk.HidingHeightsPerMask (ReadsOnly)

/-- **`ReadsOnly` with the shipped reading**, for the per-circuit circuit of a shape whose
numerator at circuit `c` is `numOf` at position `c` on the columns of `cl c`. -/
theorem readsOnly_numOf {n R P : ℕ} {w S : Fin n → ℕ} (sh : HShape n R)
    (circ : Fin n → Circuit Goldilocks) (k : Fin n → ℕ) (cl : (c : Fin n) → ColLayout (w c))
    (fixed : Fin n → ℕ → Polynomial Fp3Model) (β γ α acc0 : Fp3Model) :
    ReadsOnly (sh.circuitPer (S := S) fun c (A : Fin P → Fp3Model) =>
        numOf (circ c) (k c) c.val n (cl c) (fixed c) β γ α acc0 A)
      MaskFloor.rdAdj := by
  intro c A pj hrd hv
  have := vars_numOf_subset (circ c) (k c) c.val n (cl c) (fixed c) β γ α acc0 A hv pj rfl
  exact hrd this

end Cryptix.CertiFRI.Zk.WholeProofPer
