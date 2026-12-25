import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonStark
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonLookups
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonLookupsSoundness

/-!
# The Johnson state function with the lookup rounds over `GoldilocksExt3`

Concrete instances of the Johnson state functions with the lookup rounds
(`sdoomedTensorMultiJBL`, `Exec/Stark/JohnsonLookups.lean`) over `GoldilocksExt3`
(`Fp3Model`, `|K| = p ^ 3`), for the two multi-arity `EP1` presets.

* `roundErrJB_le_128`: every round error of the state function with the lookup
  rounds is at most `(3 / 4) / 2 ^ 128`, under the size hypotheses of
  `roundErrJ_le_128` and two more for the lookup rounds, on
  `L * 2 * itemBound` and `L * 2 * itemBound * lenBound`.
* `prob_not_goodLogTensorMultiSpongeJBL_compact400KBBalanced` (`θ = 77 / 256`,
  `L = 8`) and `_ultraCompact400KBZk` (`θ = 37 / 128`, `L = 10`): the
  probability that a computation of at most `N` sponge queries leaves a log that
  is not good for the state function with the lookup rounds is at most
  `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`.
* `soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced` and
  `_ultraCompact400KBZk`: for a system of one circuit with plain lookups and
  bounds of one shard, the probability that the pruned multi-arity batch
  verifier accepts an attempt within the bounds for which no tuple of the
  Johnson ball of the circuit both satisfies every constraint and has balanced
  lookup messages is at most `N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`.

In a good log the lookup events did not happen at the drawn challenges for the
stage-1 ball of the first active circuit of the first shard, so for a system of
one circuit and a batch of one shard the tuple of the Johnson ball that
satisfies the constraints also has balanced lookup messages
(`balanced_of_johnson`). The zero-knowledge preset is covered for the ordinary
(non-hiding) proof shape only, as in `Exec/Stark/StateTensorJohnson.lean`; the
hiding shape (`Cryptix/CertiFRI/Stark/VerifierZk.lean`) is not.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section JohnsonLookupErr

variable {D : Type} [Inhabited D] [DecidableEq D]

set_option maxRecDepth 4000 in
omit [Inhabited D] [DecidableEq D] in
/-- **The round errors with the lookup rounds over `GoldilocksExt3`.** Every
round error `roundErrJB` is at most `(3 / 4) / 2 ^ 128`, provided `L` times the
constraint, out-of-domain, `β` and `γ` bounds fit under
`(3 / 4) · p ^ 3 / 2 ^ 128`. -/
theorem roundErrJB_le_128 (sys : System Goldilocks D) (B : Bounds) (L : ℕ)
    (hC : 4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (L * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (L * (2 * itemBound sys B * lenBound sys B)) ≤
      3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrJB starkModel sys B L ((3 / 4 : ℝ) / 2 ^ 128) i ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  unfold roundErrJB lookupErrJ
  split_ifs with h0 h1
  · subst h0
    have hz : roundErrJ starkModel sys L ((3 / 4 : ℝ) / 2 ^ 128) 0 = 0 := by
      unfold roundErrJ
      exact ite_eq_left (by norm_num)
    rw [hz, add_zero, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * (2 * itemBound sys B)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hβ
    push_cast at h ⊢
    linarith
  · subst h1
    have hz : roundErrJ starkModel sys L ((3 / 4 : ℝ) / 2 ^ 128) 1 = 0 := by
      unfold roundErrJ
      exact ite_eq_left (by norm_num)
    rw [hz, add_zero, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * (2 * itemBound sys B * lenBound sys B)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hγ
    push_cast at h ⊢
    linarith
  · rw [zero_add]
    exact roundErrJ_le_128 sys L hC hZ i

end JohnsonLookupErr

section JohnsonLookupStark

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Bad sponge logs with the lookup rounds for `FriParams.compact400KBBalanced`
(`θ = 77 / 256`, `L = 8`)**, multi-arity, over `GoldilocksExt3`: per-query error
`(3 / 4) / 2 ^ 128`. -/
theorem prob_not_goodLogTensorMultiSpongeJBL_compact400KBBalanced (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (V : Variant Goldilocks GoldilocksExt3 D) (r : ℕ)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {α : Type}
    {c : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) α}
    {N : ℕ} (hc : c.QueryBound N) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun _ l => ¬ GoodLogSponge
        (sdoomedTensorMultiJBL starkModel sys V (77 / 256) B hcap) s₀ r l) c [] ≤
      N * ((3 / 4 : ℝ) / 2 ^ 128) + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact prob_not_goodLogTensorMultiSpongeJBL_le (M := starkModel) (sys := sys) (V := V)
    (θ := 77 / 256) (B := B) s₀ hcap r (by positivity) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJ_compact400KBBalanced sys hfri hcap v hs)
    (roundErrJB_le_128 sys B 8 hC hZ hβ hγ) (by positivity) hc

/-- **Bad sponge logs with the lookup rounds for `FriParams.ultraCompact400KBZk`
(`θ = 37 / 128`, `L = 10`)**, multi-arity, over `GoldilocksExt3`: per-query
error `(3 / 4) / 2 ^ 128`.

The state function is that of the ordinary (non-hiding) proof shape, with the
FRI parameters of the zero-knowledge profile. The hiding-shape verifier
(`Cryptix/CertiFRI/Stark/VerifierZk.lean`) is not covered. -/
theorem prob_not_goodLogTensorMultiSpongeJBL_ultraCompact400KBZk (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (V : Variant Goldilocks GoldilocksExt3 D) (r : ℕ)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {α : Type}
    {c : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) α}
    {N : ℕ} (hc : c.QueryBound N) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun _ l => ¬ GoodLogSponge
        (sdoomedTensorMultiJBL starkModel sys V (37 / 128) B hcap) s₀ r l) c [] ≤
      N * ((3 / 4 : ℝ) / 2 ^ 128) + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact prob_not_goodLogTensorMultiSpongeJBL_le (M := starkModel) (sys := sys) (V := V)
    (θ := 37 / 128) (B := B) s₀ hcap r (by positivity) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJ_ultraCompact400KBZk sys hfri hcap v hs)
    (roundErrJB_le_128 sys B 10 hC hZ hβ hγ) (by positivity) hc

/-- **Constraints and lookup balance with one witness for
`FriParams.compact400KBBalanced` (`θ = 77 / 256`, `L = 8`)**: incremental-sponge
pruned `Stark.verifyBatchTensorMultiArity` over `GoldilocksExt3`, for a system of
one circuit with plain lookups and bounds of one shard, with per-query error
`(3 / 4) / 2 ^ 128`. The event is that the verifier accepts an attempt within the
bounds for which no tuple of the Johnson ball of the circuit both satisfies
every constraint and has balanced lookup messages. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_compact400KBBalanced (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hone : sys.circuits.size = 1) (hplain : (sys.circuits.getD 0 default).LookupsPlain)
    (hshards : B.shards = 1)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (8 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (8 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (8 * (2 * itemBound sys B * lenBound sys B)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesBalancedTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJBL s₀ starkModel sys hcap (77 / 256) B
    hone hplain Fp3Model.two_ne_zero hshards hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8)
    (by rw [hlb]; norm_num) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJ_compact400KBBalanced sys hfri hcap v hs)
    (roundErrJB_le_128 sys B 8 hC hZ hβ hγ) (by positivity) hadv attempt

/-- **Constraints and lookup balance with one witness for
`FriParams.ultraCompact400KBZk` (`θ = 37 / 128`, `L = 10`)**, for a system of one
circuit with plain lookups and bounds of one shard, with per-query error
`(3 / 4) / 2 ^ 128`.

The theorem applies the FRI parameters of the zero-knowledge profile to the
ordinary (non-hiding) proof shape that `Stark.verifyBatchTensorMultiArity`
accepts. Acceptance by the hiding-shape verifier
(`Cryptix/CertiFRI/Stark/VerifierZk.lean`), which reads a randomizer matrix and twice
as many quotient chunks per circuit, is not covered by it. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJBL_ultraCompact400KBZk (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hone : sys.circuits.size = 1) (hplain : (sys.circuits.getD 0 default).LookupsPlain)
    (hshards : B.shards = 1)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B)) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 128 * (10 * (2 * itemBound sys B * lenBound sys B)) ≤
      3 * Goldilocks.order ^ 3)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B (attempt out.1) ∧
            BatchViolatesBalancedTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l f
              (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJBL s₀ starkModel sys hcap (37 / 128) B
    hone hplain Fp3Model.two_ne_zero hshards hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10)
    (by rw [hlb]; norm_num) (by positivity) hfslots
    (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJ_ultraCompact400KBZk sys hfri hcap v hs)
    (roundErrJB_le_128 sys B 10 hC hZ hβ hγ) (by positivity) hadv attempt

end JohnsonLookupStark

end Cryptix.CertiFRI.P3.GoldilocksExt3
