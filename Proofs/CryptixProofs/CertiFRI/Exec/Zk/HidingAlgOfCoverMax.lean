import Cryptix.CertiFRI.P3.ZkFixedLevels
import CryptixProofs.CertiFRI.Exec.TensorExec

/-!
# The weight checks hold at the record bounds of the shape

The verifier weighs column `col` of the `o`-th opening group of a level by the opening weight `o`
times the column weight `col`. Every group of a level has an index below the number of groups of
the level, at most `maxOpeningsPerHeight` (all groups of a level have the same height), and at
most `maxWidth` columns. So `coverB` holds on every claim shape, for every batch selection, at
record bounds `mw ≥ maxWidth` and `mo ≥ maxOpeningsPerHeight`: the record bounds the tensor
schedule fixes for the shape.

* `coverB_of_max`: **`coverB` at the record bounds of the shape**;
* `fixCoverB_of_max`: the same on the fixed batch.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3

/-- **`coverB` holds at record bounds at least the widest matrix and the most opening groups of
a height.** -/
theorem coverB_of_max (sel : ℕ → Bool) (lb lg : ℕ) (sch : List ℕ) (sh : ClaimShape) {mw mo : ℕ}
    (hmw : maxWidth sh ≤ mw) (hmo : maxOpeningsPerHeight lb sh ≤ mo) :
    ZkFixedLevels.coverB sel lb lg sch sh mw mo = true := by
  simp only [ZkFixedLevels.coverB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq]
  intro j _ oo hoo
  refine Or.inr ⟨?_, ?_⟩
  · have hlt : oo.2 < (levelOpenings lb sh lg (cumLogArity sch j)).length := by
      obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hoo
      rw [← he]
      simp only [List.getElem_zipIdx, zero_add]
      simpa using hk
    exact lt_of_lt_of_le hlt
      ((Exec.length_levelOpenings_le_maxOpeningsPerHeight lb sh lg _).trans hmo)
  · have hm : oo.1 ∈ levelOpenings lb sh lg (cumLogArity sch j) := List.fst_mem_of_mem_zipIdx hoo
    exact (Exec.width_le_maxWidth_of_mem_openingRefs (List.mem_filter.mp hm).1).trans hmw

/-- **`fixCoverB` at the record bounds of the shape.** -/
theorem fixCoverB_of_max (lb lg : ℕ) (sch : List ℕ) (sh : ClaimShape) {mw mo : ℕ}
    (hmw : maxWidth sh ≤ mw) (hmo : maxOpeningsPerHeight lb sh ≤ mo) :
    ZkFixedLevels.fixCoverB lb lg sch sh mw mo = true :=
  coverB_of_max _ lb lg sch sh hmw hmo

end Cryptix.CertiFRI.Zk.WholeProof
