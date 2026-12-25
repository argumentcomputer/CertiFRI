import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFriVals

/-!
# The folding rounds of the shifted model

The codeword of round `i` lives on the coset `t_i · D_i`, `t_i = s ^ (2 ^ cum_i)` with `s` the
coset shift and `cum_i` the cumulative log arity before round `i` (`friPt`). The verifier's fold
of round `i` interpolates at the unshifted subgroup points, so a row holding the values of a
polynomial `P` at `t_i · x` folds with `β_i` to the values of `fold_{β_i t_i}(P)` at
`t_i ^ A · x' = t_{i+1} · x'`. The rounds of the shifted model (`recRs2`) therefore fold with the
challenges `β_i · t_i`.

* `recT`: the shift `t_i` of round `i`; `recT_zero`, `recT_ne_zero`, `recT_succ`;
* `recRs2`, `length_recRs2`, `recRs2_getD`: the rounds of the shifted model.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Polynomial

variable {kOpen mw mo nR q lg : ℕ}

section Rounds

variable (pub : SinglePublic)

/-- The shift of round `i`: `s ^ (2 ^ cum_i)`, in the extension. -/
noncomputable def recT (i : ℕ) : Fp3Model :=
  algebraMap GoldilocksField Fp3Model
    (Goldilocks.toZMod TwoAdicOps.cosetShift ^ (2 ^ cumLogArity (pubSchedule pub) i))

theorem recT_zero :
    recT pub 0 =
      algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod TwoAdicOps.cosetShift) := by
  simp only [recT, cumLogArity_zero, pow_zero, pow_one]

theorem recT_ne_zero (i : ℕ) : recT pub i ≠ 0 := by
  unfold recT
  rw [ne_eq, map_eq_zero_iff _ (algebraMap GoldilocksField Fp3Model).injective]
  exact pow_ne_zero _ goldilocks_cosetShift_ne_zero

/-- `t_{i+1} = t_i ^ (2 ^ a_i)`. -/
theorem recT_succ {i : ℕ} (hi : i < (pubSchedule pub).length) :
    recT pub (i + 1) = recT pub i ^ (2 ^ (pubSchedule pub).getD i 1) := by
  unfold recT
  rw [← map_pow, ← pow_mul, ← pow_add, cumLogArity_succ_getD hi]

/-- The rounds of the shifted model: the arities `2 ^ a` of the key's schedule and the folding
challenges `β_i · t_i` of the record. -/
noncomputable def recRs2 (x : Rec kOpen mw mo nR q lg) : List (ℕ × Fp3Model) :=
  (pubSchedule pub).zipIdx.map fun ai => (2 ^ ai.1, recBeta x ai.2 * recT pub ai.2)

theorem length_recRs2 (x : Rec kOpen mw mo nR q lg) :
    (recRs2 pub x).length = (pubSchedule pub).length := by
  simp [recRs2]

theorem recRs2_getD (x : Rec kOpen mw mo nR q lg) (j : ℕ) :
    (recRs2 pub x).getD j (1, 0) =
      if j < (pubSchedule pub).length then
        (2 ^ (pubSchedule pub).getD j 1, recBeta x j * recT pub j)
      else (1, 0) := by
  split
  · next hj =>
    rw [List.getD_eq_getElem _ _ (by rw [length_recRs2]; exact hj)]
    simp [recRs2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · next hj =>
    rw [List.getD_eq_default]
    rw [length_recRs2]
    omega

end Rounds

end Cryptix.CertiFRI.Zk.WholeProof
