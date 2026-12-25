import CryptixProofs.CertiFRI.Exec.Stark.OneShardOpenDefs

/-!
# Separation of the stage-1 shard ball at a random point

In the Johnson regime the stage-1 shard ball (`InShardBall ... w01`) lies in a finset of at most
`L` tuples. Two distinct tuples of this finset differ in some coordinate, and the difference is a
non-zero polynomial of degree at most `2 ^ maxLogDegree`; it vanishes at no more than that many
points. A union bound over the ordered pairs of the finset bounds the fraction of points `z` at
which two distinct members of the ball take the same values.

## Main results
* `fractionLE_zetaSeparates01`: `ZetaSeparates01` fails for at most a fraction
  `L ^ 2 · 2 ^ maxLogDegree / |K|` of the points.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D]

/-- **Distinct members of the stage-1 shard ball differ at a random point**: the points at which
two distinct members of the ball agree in every coordinate form a fraction at most
`L ^ 2 · 2 ^ maxLogDegree / |K|`. -/
theorem fractionLE_zetaSeparates01 [Fintype K] {M : StarkModel F EF K} {sys : System F D}
    {θ : ℝ} {L : ℕ} {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 : D}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hdeg : ∀ pos, logDegrees.getD pos 0 ≤ sys.maxLogDegree) :
    FractionLE (fun z : K => ¬ ZetaSeparates01 M sys θ com active logDegrees stage1 z)
      (L * (L * ((2 ^ sys.maxLogDegree : ℕ) / Fintype.card K))) := by
  classical
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinset (M := M) (sys := sys) com active logDegrees
    stage1 default default w01 hθ0 hθ1 hgap hL htwo
  set Ball := fun U : ShardTuple sys active w01 K =>
    InShardBall M sys com active logDegrees stage1 default default θ w01 U
  have hpair : ∀ U ∈ S, ∀ U' ∈ S, FractionLE (fun z : K =>
      U ≠ U' ∧ Ball U ∧ Ball U' ∧ ∀ i j, (U i j).eval z = (U' i j).eval z)
      ((2 ^ sys.maxLogDegree : ℕ) / Fintype.card K) := by
    intro U _ U' _
    by_cases hpre : U ≠ U' ∧ Ball U ∧ Ball U'
    · obtain ⟨hne, hU, hU'⟩ := hpre
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      have hp : U i j - U' i j ≠ 0 := sub_ne_zero.mpr hj
      have hnat : ∀ P : K[X], P.degree < (2 ^ logDegrees.getD i.val 0 + 1 : ℕ) →
          P.natDegree ≤ 2 ^ sys.maxLogDegree := fun P hP =>
        (natDegree_le_iff_degree_le.mpr (Order.le_of_lt_succ (by exact_mod_cast hP))).trans
          (Nat.pow_le_pow_right (by norm_num) (hdeg i.val))
      have hdle : (U i j - U' i j).natDegree ≤ 2 ^ sys.maxLogDegree :=
        (natDegree_sub_le _ _).trans (max_le (hnat _ (hU.1 i j)) (hnat _ (hU'.1 i j)))
      refine ((fractionLE_eval_eq_zero hp).mono_left fun z hz => ?_).mono_right ?_
      · rw [eval_sub, hz.2.2.2 i j, sub_self]
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hdle) (Nat.cast_nonneg _)
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun z hz =>
        hpre ⟨hz.1, hz.2.1, hz.2.2.1⟩
  have hone : ∀ U ∈ S, FractionLE (fun z : K => ∃ U' ∈ S,
      U ≠ U' ∧ Ball U ∧ Ball U' ∧ ∀ i j, (U i j).eval z = (U' i j).eval z)
      (L * ((2 ^ sys.maxLogDegree : ℕ) / Fintype.card K)) := fun U hU =>
    fractionLE_exists_mem_finset (by positivity) hS (hpair U hU)
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun z hz => ?_
  simp only [ZetaSeparates01, not_forall] at hz
  obtain ⟨U, U', hU, hU', hagree, hne⟩ := hz
  exact ⟨U, hmemS U hU, U', hmemS U' hU', hne, hU, hU', hagree⟩

end Cryptix.CertiFRI.Exec.Stark
