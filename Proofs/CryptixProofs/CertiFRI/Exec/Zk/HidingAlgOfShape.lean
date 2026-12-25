import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshFriPhase

/-!
# The tree conditions of freshness from the heights of the committed groups

The conditions `StarkTreesOk` and `FriTreesOk` of the freshness bounds need, for every committed
group, that it is not empty, that its height is at most `h`, that its height groups fit the salt
table, and bounds `LS`, `NN` on its salted inputs and compressions. All but the first two follow
from the height alone, for the salt table of `h + 1` heights and `2 ^ h` rows:

* `mmcsLs_add_one_le`, `mmcsNn_add_two_le`: a tree of depth `d` has at most `2 ^ (d + 1) − 1`
  salted inputs (a leaf per row of the top group, at most one injected input per node) and at most
  `2 ^ (d + 1) − 2` compressions;
* `treeOkG_of_height`, `treeOk_of_height`: a non-empty group of height at most `h` meets the
  conditions with `H = h + 1`, `L = 2 ^ h`, `LS = NN = 2 · 2 ^ h`;
* `starkTreesOk_of_heights`, `friTreesOk_of_heights`: the conditions of the STARK and FRI parts
  from the heights of the committed groups of an algebraic part.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Stark (saltGroups)
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

theorem mmcsLs_add_one_le (has : ℕ → Bool) : ∀ d h, mmcsLs has d h + 1 ≤ 2 * 2 ^ d
  | 0, _ => by simp [mmcsLs]
  | d + 1, h => by
    have := mmcsLs_add_one_le has d (h + 1)
    simp only [mmcsLs, pow_succ]
    split <;> omega

theorem mmcsNn_add_two_le (has : ℕ → Bool) : ∀ d h, mmcsNn has d h + 2 ≤ 2 * 2 ^ d
  | 0, _ => by simp [mmcsNn]
  | d + 1, h => by
    have := mmcsNn_add_two_le has d (h + 1)
    simp only [mmcsNn, pow_succ]
    split <;> omega

/-- **A non-empty group of height at most `h` meets the tree conditions** for the salt table of
`h + 1` heights and `2 ^ h` rows. -/
theorem treeOkG_of_height {T : Type} {ms : List (Matrix T)} {h : ℕ} (hne : ms ≠ [])
    (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ h) :
    TreeOkG ms (h + 1) (2 ^ h) h (2 * 2 ^ h) (2 * 2 ^ h) := by
  have hp : 2 ^ Merkle.maxLogHeight (dimsOf ms).toList ≤ 2 ^ h :=
    Nat.pow_le_pow_right (by norm_num) ht
  refine ⟨hne, fun x hx => ?_, ht, ?_, ?_⟩
  · have hx' := (mem_saltGroups.mp hx).1
    exact ⟨by omega, Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  · have := mmcsLs_add_one_le (Merkle.hasHeight (dimsOf ms).toList)
      (Merkle.maxLogHeight (dimsOf ms).toList) 0
    omega
  · have := mmcsNn_add_two_le (Merkle.hasHeight (dimsOf ms).toList)
      (Merkle.maxLogHeight (dimsOf ms).toList) 0
    omega

theorem treeOk_of_height {ms : List (Matrix Goldilocks)} {h : ℕ} (hne : ms ≠ [])
    (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ h) :
    TreeOk ms (h + 1) (2 ^ h) h (2 * 2 ^ h) (2 * 2 ^ h) :=
  let t := treeOkG_of_height hne ht
  ⟨t.ne, t.fit, t.height, t.ls, t.nn⟩

/-- **The tree conditions of the STARK part** from the heights of its committed groups. -/
theorem starkTreesOk_of_heights {alg : HidingAlg} {h : ℕ}
    (h1 : alg.stage1 ≠ [] ∧ Merkle.maxLogHeight (dimsOf alg.stage1).toList ≤ h)
    (h2 : ∀ x y, alg.stage2 x y ≠ [] ∧
      Merkle.maxLogHeight (dimsOf (alg.stage2 x y)).toList ≤ h)
    (h3 : ∀ x y z, alg.quotient x y z ≠ [] ∧
      Merkle.maxLogHeight (dimsOf (alg.quotient x y z)).toList ≤ h) :
    StarkTreesOk alg (h + 1) (2 ^ h) h (2 * 2 ^ h) (2 * 2 ^ h) :=
  ⟨treeOk_of_height h1.1 h1.2, fun x y => treeOk_of_height (h2 x y).1 (h2 x y).2,
    fun x y z => treeOk_of_height (h3 x y z).1 (h3 x y z).2⟩

/-- **The tree conditions of the folding rounds** from the heights of the round matrices. -/
theorem friTreesOk_of_heights {alg : HidingAlg} {h : ℕ}
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h) :
    FriTreesOk alg (h + 1) (2 ^ h) h (2 * 2 ^ h) (2 * 2 ^ h) :=
  fun ch sched betas i => treeOkG_of_height (List.cons_ne_nil _ _) (hfri ch sched betas i)

end Cryptix.CertiFRI.Zk.WholeProof
