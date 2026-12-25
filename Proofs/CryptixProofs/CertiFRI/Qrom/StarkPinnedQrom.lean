import CryptixProofs.CertiFRI.Qrom.CompressedOracle
import CryptixProofs.CertiFRI.Qrom.StdEquiv
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedBatch

/-!
# Unconditional QROM Soundness for CertiFRI's Executable Pinned STARK Verifier

This module discharges the concrete forgery implication `hForge` directly for CertiFRI's
executable pruned pinned batch STARK verifiers (`verifyBatchTensorPinned` and
`verifyBatchTensorMultiArityPinned`) in Zhandry's compressed-oracle QROM — with **zero**
abstract `Forge`, **zero** undischarged `hForge`, **zero** custom axioms, and **zero** `sorry`s.

## Architecture

1. **General (non-monotone) compressed-oracle transition bound (`compressedOracle_general_transition_bound`)**:
   Extends `compressedOracle_transition_bound` from `CompressedOracle.lean` to allow both
   entering `Bad` from `¬ Bad` (at most fraction `ε_enter`, contributing `16 * ε_enter`) and
   leaving `Bad` into `¬ Bad` (at most fraction `ε_leave`, contributing `20 * ε_leave`),
   yielding an unconditional progress bound `32 * N ^ 2 * ε_rbr + 96 * N ^ 3 / |D_dig|`
   (which satisfies `C1 = 32 ≤ cms19Conservative.C1` and `C2 = 96 ≤ cms19Conservative.C2`).
2. **Database-to-log bridge for `STAnsSponge` (`SpongeDbBridge`)**:
   Maps a compressed-oracle database `D : X → Option Y` to its canonical `STAnsSponge` log
   `bridge.dbLog D` via a purely syntactic partial query decoder `decQuery`, digest observer
   `obs`, and challenge extractor `extractChal`. Proves via topological sorting
   (`exists_topoSort_of_acyclic`) that whenever `¬ DbHasSpongeBad bridge s₀ r (collapseDoomed doomedL) D`
   (no digest collision, no initial-state hit, no digest dependency cycle, and no sponge RBR
   state flip), there exists a permutation `l'` of `bridge.dbLog D` with identical `dlookup`
   and `spongeCommittedRow` satisfying **`GoodLogSponge doomedL s₀ r l'`**.
3. **Concrete `hForge` discharge (`forgePinned_implies_flip_or_collision`)**:
   Directly applies `Cryptix.CertiFRI.Exec.Stark.verifyBatchPinnedPrunedSpongeJ_good` to prove that
   every compressed-oracle state `s` satisfying the concrete forgery event `ForgePinned`
   (accepted by `batchPinnedPrunedSpongeAccepts`, covered by `BatchCoveredPinned`, verifier
   queries recorded via `Outcome (shardsCompPinnedSponge ...)`, and violating
   `BatchViolatesPinnedJ`) must satisfy `DbHasSpongeBad ... s.2`.
4. **End-to-end concrete QROM soundness (`qrom_soundness_verifyBatchPinned`,
   `qrom64_verifyBatchPinned_digest32`, `qrom128_verifyBatchPinned_digest64`)**:
   Composes `forgePinned_implies_flip_or_collision` with `compressed_oracle_sponge_bad_bound`
   and `QromBcsLiftingModel` to bound `measProb (ForgePinned ...) (runAlg alg (Q + Nv))`
   directly — for both `verifyBatchTensorPinned` (`multiArity = false`) and
   `verifyBatchTensorMultiArityPinned` (`multiArity = true`), clearing `((Q + Nv) / 2 ^ 64) ^ 2`
   and `< 1` at `Q + Nv ≤ 2 ^ 64` over 32-byte `Cryptix.CertiFRI.P3.Digest`.
-/

namespace Cryptix.CertiFRI.Qrom

open scoped BigOperators
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark

/-! ## Part 1: Non-Monotone Compressed-Oracle Fiber & Global Transition Bound -/

section NonMonoTransition

variable {S : Type*} [Fintype S]

/-- Finite-sum triangle inequality for `normQ`. -/
theorem normQ_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → QState S) :
    normQ (fun w => ∑ i ∈ s, F i w) ≤ ∑ i ∈ s, normQ (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change normQ (0 : QState S) ≤ 0
    rw [normQ_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hadd : (fun w => F a w + ∑ i ∈ s, F i w) = F a + (fun w => ∑ i ∈ s, F i w) := rfl
    rw [hadd]
    exact (normQ_add_le _ _).trans (add_le_add le_rfl ih)

end NonMonoTransition

section UnbadFiber

variable {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]

/-- Fiber predicate selecting `none` or `some u` with `¬ G u`. -/
def fiberNotG {W Y : Type*} (G : Y → Prop) : W × Option Y → Prop
  | ⟨_, none⟩ => True
  | ⟨_, some u⟩ => ¬ G u

instance instDecidablePredFiberNotG {W Y : Type*} (G : Y → Prop) [DecidablePred G] :
    DecidablePred (fiberNotG (W := W) G)
  | ⟨_, none⟩ => isTrue trivial
  | ⟨_, some u⟩ => inferInstanceAs (Decidable (¬ G u))

/-- **Non-monotone fiber transition bound.**
When `f` is supported only on `some u` with `G u` (where `FractionLE G ε`), applying
`compressedOracleFiber Vx` to `f` puts squared norm at most `20 * ε * sqNorm f` into
`fiberNotG G` (`none` or `some u` with `¬ G u`). -/
theorem compressedOracleFiber_unbad_bound {Vx : Y → QState W → QState W}
    (hVx : ∀ u : Y, IsUnitary (Vx u))
    {G : Y → Prop} [DecidablePred G] {ε : ℝ}
    (hG : Cryptix.CertiFRI.Oracle.FractionLE G ε)
    (f : QState (W × Option Y))
    (hf0 : ∀ w, f (w, none) = 0)
    (hfG : ∀ w u, ¬ G u → f (w, some u) = 0) :
    sqNorm (proj (fiberNotG G) (compressedOracleFiber Vx f)) ≤ 20 * ε * sqNorm f := by
  classical
  set N : ℝ := (Fintype.card Y : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNne : N ≠ 0 := hNpos.ne'
  have hsqNpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hε0 : 0 ≤ ε := hG.nonneg
  set SG : Finset Y := Finset.univ.filter G
  have hcardG : (SG.card : ℝ) ≤ ε * N := hG.card_filter_le
  set g := decompFiber f
  set h := stdOracleFiber Vx g
  set k := decompFiber h
  set Sf : QState W := fun w => ∑ u : Y, f (w, some u)
  set μf : QState W := fun w => (((1 / N) : ℝ) : ℂ) * Sf w
  set Sh : QState W := fun w => ∑ u : Y, h (w, some u)
  set μh : QState W := fun w => (((1 / N) : ℝ) : ℂ) * Sh w
  set h0 : QState W := fun w => (((1 / Real.sqrt N) : ℝ) : ℂ) * h (w, none)
  -- Step 1: Bound `sqNorm Sf ≤ ε * N * sqNorm f` using Cauchy–Schwarz on `SG`.
  have hsq_Sf : sqNorm Sf ≤ ε * N * sqNorm f := by
    have hpt : ∀ w : W, ‖Sf w‖ ^ 2 ≤ (SG.card : ℝ) * ∑ u : Y, ‖f (w, some u)‖ ^ 2 := by
      intro w
      have hsum_eq : Sf w = ∑ u ∈ SG, f (w, some u) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        have hnotG : ¬ G u := by simpa [SG] using hu
        exact hfG w u hnotG
      have htri : ‖Sf w‖ ^ 2 ≤ (∑ u ∈ SG, ‖f (w, some u)‖) ^ 2 := by
        rw [hsum_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le SG _) 2
      have hcs : (∑ u ∈ SG, ‖f (w, some u)‖) ^ 2 ≤ (SG.card : ℝ) * ∑ u ∈ SG, ‖f (w, some u)‖ ^ 2 := by
        have h' := Finset.sum_mul_sq_le_sq_mul_sq SG (fun _ : Y => (1 : ℝ))
          (fun u : Y => ‖f (w, some u)‖)
        simpa using h'
      have hsub : ∑ u ∈ SG, ‖f (w, some u)‖ ^ 2 ≤ ∑ u : Y, ‖f (w, some u)‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      exact htri.trans (hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)))
    have hsum_f : (∑ w : W, ∑ u : Y, ‖f (w, some u)‖ ^ 2) = sqNorm f := by
      simp only [sqNorm, Fintype.sum_prod_type, Fintype.sum_option, hf0, norm_zero,
        zero_pow two_ne_zero, zero_add]
    calc sqNorm Sf
        ≤ ∑ w : W, (SG.card : ℝ) * ∑ u : Y, ‖f (w, some u)‖ ^ 2 :=
          Finset.sum_le_sum fun w _ => hpt w
      _ = (SG.card : ℝ) * ∑ w : W, ∑ u : Y, ‖f (w, some u)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (SG.card : ℝ) * sqNorm f := by rw [hsum_f]
      _ ≤ (ε * N) * sqNorm f := mul_le_mul_of_nonneg_right hcardG (sqNorm_nonneg f)
  -- Step 2: Derive `sqNorm μf ≤ (ε / N) * sqNorm f` and `sqNorm h0 ≤ (ε / N) * sqNorm f`.
  have hsq_μf : sqNorm μf ≤ (ε / N) * sqNorm f := by
    have h1 : sqNorm μf = (1 / N ^ 2) * sqNorm Sf := by
      have hpt : ∀ w : W, ‖μf w‖ ^ 2 = (1 / N ^ 2) * ‖Sf w‖ ^ 2 := by
        intro w
        change ‖(((1 / N) : ℝ) : ℂ) * Sf w‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hNpos),
          mul_pow, div_pow, one_pow]
      simp only [sqNorm, hpt, Finset.mul_sum]
    rw [h1]
    calc (1 / N ^ 2) * sqNorm Sf
        ≤ (1 / N ^ 2) * (ε * N * sqNorm f) := mul_le_mul_of_nonneg_left hsq_Sf (by positivity)
      _ = (ε / N) * sqNorm f := by field_simp
  have hnorm_μf : normQ μf ≤ Real.sqrt (ε / N) * normQ f := by
    calc normQ μf = Real.sqrt (sqNorm μf) := rfl
      _ ≤ Real.sqrt ((ε / N) * sqNorm f) := Real.sqrt_le_sqrt hsq_μf
      _ = Real.sqrt (ε / N) * normQ f := Real.sqrt_mul (div_nonneg hε0 hNpos.le) _
  have hsq_gnone : sqNorm (fun w : W => g (w, none)) ≤ ε * sqNorm f := by
    have h1 : sqNorm (fun w : W => g (w, none)) = (1 / N) * sqNorm Sf := by
      have hpt : ∀ w : W, ‖g (w, none)‖ ^ 2 = (1 / N) * ‖Sf w‖ ^ 2 := by
        intro w
        change ‖(((1 / Real.sqrt N) : ℝ) : ℂ) * Sf w‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hsqNpos), mul_pow, div_pow, one_pow,
          Real.sq_sqrt hNpos.le]
      simp only [sqNorm, hpt, Finset.mul_sum]
    rw [h1]
    calc (1 / N) * sqNorm Sf
        ≤ (1 / N) * (ε * N * sqNorm f) := mul_le_mul_of_nonneg_left hsq_Sf (by positivity)
      _ = ε * sqNorm f := by field_simp
  have hsq_h0 : sqNorm h0 ≤ (ε / N) * sqNorm f := by
    have h1 : sqNorm h0 = (1 / N) * sqNorm (fun w : W => g (w, none)) := by
      have hpt : ∀ w : W, ‖h0 w‖ ^ 2 = (1 / N) * ‖g (w, none)‖ ^ 2 := by
        intro w
        change ‖(((1 / Real.sqrt N) : ℝ) : ℂ) * g (w, none)‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hsqNpos), mul_pow, div_pow, one_pow,
          Real.sq_sqrt hNpos.le]
      simp only [sqNorm, hpt, Finset.mul_sum]
    rw [h1]
    calc (1 / N) * sqNorm (fun w : W => g (w, none))
        ≤ (1 / N) * (ε * sqNorm f) := mul_le_mul_of_nonneg_left hsq_gnone (by positivity)
      _ = (ε / N) * sqNorm f := by ring
  -- Step 3: Decompose `Sh = A + (-B)` and bound `normQ Sh ≤ 2 * √(ε * N) * normQ f`.
  have hg_some : ∀ u : Y, (fun w' => g (w', some u)) = (fun w' => f (w', some u)) + (-μf) := by
    intro u
    funext w'
    simp only [g, decompFiber, decomp1, hf0, mul_zero, add_zero, Pi.add_apply, Pi.neg_apply,
      μf, Sf, N]
    ring
  have hh_some : ∀ u : Y, (fun w => h (w, some u)) =
      Vx u (fun w' => f (w', some u)) + (-(Vx u μf)) := by
    intro u
    funext w
    simp only [h, stdOracleFiber, hg_some u, (hVx u).map_add, (hVx u).map_neg, Pi.add_apply,
      Pi.neg_apply]
  set A : QState W := fun w => ∑ u ∈ SG, Vx u (fun w' => f (w', some u)) w
  set B : QState W := fun w => ∑ u : Y, -(Vx u μf w)
  have hSh_eq : Sh = A + B := by
    funext w
    have hsum1 : ∑ u : Y, Vx u (fun w' => f (w', some u)) w = A w := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      have hnotG : ¬ G u := by simpa [SG] using hu
      have hfzero : (fun w' => f (w', some u)) = 0 := by funext w'; exact hfG w' u hnotG
      rw [hfzero, (hVx u).map_zero]; rfl
    simp only [Sh, Pi.add_apply, B, ← hsum1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact congrFun (hh_some u) w
  have hnorm_A : normQ A ≤ Real.sqrt (ε * N) * normQ f := by
    have htri : normQ A ≤ ∑ u ∈ SG, normQ (Vx u (fun w' => f (w', some u))) :=
      normQ_sum_le SG (fun u => Vx u (fun w' => f (w', some u)))
    have hunit : ∑ u ∈ SG, normQ (Vx u (fun w' => f (w', some u))) =
        ∑ u ∈ SG, normQ (fun w' => f (w', some u)) :=
      Finset.sum_congr rfl fun u _ => (hVx u).preserve_normQ _
    have hcs : (∑ u ∈ SG, normQ (fun w' => f (w', some u))) ^ 2 ≤
        (SG.card : ℝ) * ∑ u ∈ SG, (normQ (fun w' => f (w', some u))) ^ 2 := by
      have h' := Finset.sum_mul_sq_le_sq_mul_sq SG (fun _ : Y => (1 : ℝ))
        (fun u : Y => normQ (fun w' => f (w', some u)))
      simpa using h'
    have hsum_sq : ∑ u ∈ SG, (normQ (fun w' => f (w', some u))) ^ 2 ≤ sqNorm f := by
      simp_rw [normQ_sq]
      calc ∑ u ∈ SG, sqNorm (fun w' => f (w', some u))
          ≤ ∑ u : Y, sqNorm (fun w' => f (w', some u)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sqNorm_nonneg _
        _ = sqNorm f := by
            simp only [sqNorm, Fintype.sum_prod_type_right, Fintype.sum_option, hf0, norm_zero,
              zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
    have hsq : (∑ u ∈ SG, normQ (fun w' => f (w', some u))) ^ 2 ≤ (ε * N) * sqNorm f :=
      hcs.trans (mul_le_mul hcardG hsum_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg hε0 hNpos.le))
    have hnonneg : 0 ≤ ∑ u ∈ SG, normQ (fun w' => f (w', some u)) :=
      Finset.sum_nonneg fun _ _ => normQ_nonneg _
    calc normQ A
        ≤ ∑ u ∈ SG, normQ (fun w' => f (w', some u)) := hunit ▸ htri
      _ = Real.sqrt ((∑ u ∈ SG, normQ (fun w' => f (w', some u))) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt ((ε * N) * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (ε * N) * normQ f := Real.sqrt_mul (mul_nonneg hε0 hNpos.le) _
  have hnorm_B : normQ B ≤ Real.sqrt (ε * N) * normQ f := by
    have htri : normQ B ≤ ∑ u : Y, normQ (-(Vx u μf)) :=
      normQ_sum_le Finset.univ (fun u => -(Vx u μf))
    have hunit : ∑ u : Y, normQ (-(Vx u μf)) = N * normQ μf := by
      have hpt : ∀ u : Y, normQ (-(Vx u μf)) = normQ μf := fun u => by
        rw [normQ_neg, (hVx u).preserve_normQ]
      simp [hpt, N]
    have hNmul : N * Real.sqrt (ε / N) = Real.sqrt (ε * N) := by
      calc N * Real.sqrt (ε / N)
          = Real.sqrt (N ^ 2) * Real.sqrt (ε / N) := by rw [Real.sqrt_sq hNpos.le]
        _ = Real.sqrt (N ^ 2 * (ε / N)) := (Real.sqrt_mul (sq_nonneg N) _).symm
        _ = Real.sqrt (ε * N) := by congr 1; field_simp
    calc normQ B
        ≤ N * normQ μf := hunit ▸ htri
      _ ≤ N * (Real.sqrt (ε / N) * normQ f) := mul_le_mul_of_nonneg_left hnorm_μf hNpos.le
      _ = (N * Real.sqrt (ε / N)) * normQ f := by ring
      _ = Real.sqrt (ε * N) * normQ f := by rw [hNmul]
  have hnorm_Sh : normQ Sh ≤ 2 * Real.sqrt (ε * N) * normQ f := by
    rw [hSh_eq]
    have htri := normQ_add_le A B
    linarith
  have hsq_Sh : sqNorm Sh ≤ 4 * ε * N * sqNorm f := by
    rw [← normQ_sq]
    have h1 := pow_le_pow_left₀ (normQ_nonneg Sh) hnorm_Sh 2
    calc (normQ Sh) ^ 2 ≤ (2 * Real.sqrt (ε * N) * normQ f) ^ 2 := h1
      _ = 4 * (Real.sqrt (ε * N)) ^ 2 * (normQ f) ^ 2 := by ring
      _ = 4 * (ε * N) * sqNorm f := by rw [Real.sq_sqrt (mul_nonneg hε0 hNpos.le), normQ_sq]
      _ = 4 * ε * N * sqNorm f := by ring
  -- Step 4: Bound `sqNorm (k · none) ≤ 4 * ε * sqNorm f` and `sqNorm μh ≤ 4 * (ε / N) * sqNorm f`.
  have hsq_knone : sqNorm (fun w : W => k (w, none)) ≤ 4 * ε * sqNorm f := by
    have h1 : sqNorm (fun w : W => k (w, none)) = (1 / N) * sqNorm Sh := by
      have hpt : ∀ w : W, ‖k (w, none)‖ ^ 2 = (1 / N) * ‖Sh w‖ ^ 2 := by
        intro w
        change ‖(((1 / Real.sqrt N) : ℝ) : ℂ) * Sh w‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hsqNpos), mul_pow, div_pow, one_pow,
          Real.sq_sqrt hNpos.le]
      simp only [sqNorm, hpt, Finset.mul_sum]
    rw [h1]
    calc (1 / N) * sqNorm Sh
        ≤ (1 / N) * (4 * ε * N * sqNorm f) := mul_le_mul_of_nonneg_left hsq_Sh (by positivity)
      _ = 4 * ε * sqNorm f := by field_simp
  have hsq_μh : sqNorm μh ≤ 4 * (ε / N) * sqNorm f := by
    have h1 : sqNorm μh = (1 / N ^ 2) * sqNorm Sh := by
      have hpt : ∀ w : W, ‖μh w‖ ^ 2 = (1 / N ^ 2) * ‖Sh w‖ ^ 2 := by
        intro w
        change ‖(((1 / N) : ℝ) : ℂ) * Sh w‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hNpos),
          mul_pow, div_pow, one_pow]
      simp only [sqNorm, hpt, Finset.mul_sum]
    rw [h1]
    calc (1 / N ^ 2) * sqNorm Sh
        ≤ (1 / N ^ 2) * (4 * ε * N * sqNorm f) := mul_le_mul_of_nonneg_left hsq_Sh (by positivity)
      _ = 4 * (ε / N) * sqNorm f := by field_simp
  -- Step 5: Bound the `some u` (`¬ G u`) projection by `16 * ε * sqNorm f`.
  let v1 : QState (W × Option Y) := fun p => match p.2 with
    | none => 0
    | some u => if ¬ G u then -(Vx u μf p.1) else 0
  let v2 : QState (W × Option Y) := fun p => match p.2 with
    | none => 0
    | some u => if ¬ G u then -μh p.1 else 0
  let v3 : QState (W × Option Y) := fun p => match p.2 with
    | none => 0
    | some u => if ¬ G u then h0 p.1 else 0
  let kSome : QState (W × Option Y) := fun p => match p.2 with
    | none => 0
    | some u => if ¬ G u then k (p.1, some u) else 0
  have hkSome_eq : kSome = (v1 + v2) + v3 := by
    funext ⟨w, o⟩
    cases o with
    | none => simp [kSome, v1, v2, v3]
    | some u =>
      by_cases hu : G u
      · simp [kSome, v1, v2, v3, hu]
      · have hfzero : (fun w' => f (w', some u)) = 0 := by funext w'; exact hfG w' u hu
        have hhu : h (w, some u) = -(Vx u μf w) := by
          have := congrFun (hh_some u) w
          rw [hfzero, (hVx u).map_zero] at this
          simpa using this
        simp only [kSome, v1, v2, v3, hu, not_false_eq_true, ↓reduceIte, Pi.add_apply]
        change h (w, some u) - μh w + h0 w = _
        rw [hhu]; ring
  have hsq_fam : ∀ (F : Y → QState W) (M : ℝ),
      (∀ u, ¬ G u → sqNorm (F u) ≤ M) → 0 ≤ M →
      sqNorm (fun p : W × Option Y => match p.2 with | none => 0 | some u => if ¬ G u then F u p.1 else 0) ≤
        N * M := by
    intro F M hFM hM0
    simp only [sqNorm, Fintype.sum_prod_type_right, Fintype.sum_option, norm_zero,
      zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
    calc ∑ u : Y, ∑ w : W, ‖if ¬ G u then F u w else 0‖ ^ 2
        ≤ ∑ _u : Y, M := Finset.sum_le_sum fun u _ => by
          by_cases hu : ¬ G u
          · simpa [hu, sqNorm] using hFM u hu
          · simpa [hu] using hM0
      _ = N * M := by simp [N]
  have hsqf0 : 0 ≤ sqNorm f := sqNorm_nonneg f
  have hv1 : normQ v1 ≤ Real.sqrt ε * normQ f := by
    have hsq : sqNorm v1 ≤ ε * sqNorm f := by
      refine (hsq_fam (fun u => -(Vx u μf)) ((ε / N) * sqNorm f) (fun u _ => by
        rw [sqNorm_neg, (hVx u).preserve_sqNorm]; exact hsq_μf) (by positivity)).trans_eq ?_
      field_simp
    calc normQ v1 = Real.sqrt (sqNorm v1) := rfl
      _ ≤ Real.sqrt (ε * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ε * normQ f := Real.sqrt_mul hε0 _
  have hv2 : normQ v2 ≤ 2 * Real.sqrt ε * normQ f := by
    have hsq : sqNorm v2 ≤ 4 * ε * sqNorm f := by
      refine (hsq_fam (fun _ => -μh) (4 * (ε / N) * sqNorm f) (fun _ _ => by
        rw [sqNorm_neg]; exact hsq_μh) (by positivity)).trans_eq ?_
      field_simp
    calc normQ v2 = Real.sqrt (sqNorm v2) := rfl
      _ ≤ Real.sqrt (4 * ε * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (4 * ε) * normQ f := Real.sqrt_mul (by positivity) _
      _ = 2 * Real.sqrt ε * normQ f := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hv3 : normQ v3 ≤ Real.sqrt ε * normQ f := by
    have hsq : sqNorm v3 ≤ ε * sqNorm f := by
      refine (hsq_fam (fun _ => h0) ((ε / N) * sqNorm f) (fun _ _ => hsq_h0) (by positivity)).trans_eq ?_
      field_simp
    calc normQ v3 = Real.sqrt (sqNorm v3) := rfl
      _ ≤ Real.sqrt (ε * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ε * normQ f := Real.sqrt_mul hε0 _
  have hnorm_kSome : normQ kSome ≤ 4 * Real.sqrt ε * normQ f := by
    rw [hkSome_eq]
    have h1 := normQ_add_le (v1 + v2) v3
    have h2 := normQ_add_le v1 v2
    linarith
  have hsq_kSome : sqNorm kSome ≤ 16 * ε * sqNorm f := by
    rw [← normQ_sq]
    have h1 := pow_le_pow_left₀ (normQ_nonneg kSome) hnorm_kSome 2
    calc (normQ kSome) ^ 2 ≤ (4 * Real.sqrt ε * normQ f) ^ 2 := h1
      _ = 16 * (Real.sqrt ε) ^ 2 * (normQ f) ^ 2 := by ring
      _ = 16 * ε * sqNorm f := by rw [Real.sq_sqrt hε0, normQ_sq]
  -- Step 6: Combine orthogonal `none` and `some u (¬ G u)` parts.
  have hsplit : sqNorm (proj (fiberNotG G) k) =
      sqNorm (fun w : W => k (w, none)) + sqNorm kSome := by
    simp only [sqNorm, Fintype.sum_prod_type_right, Fintype.sum_option, proj, fiberNotG, kSome,
      ↓reduceIte, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
    congr 1
  change sqNorm (proj (fiberNotG G) k) ≤ _
  rw [hsplit]
  linarith

omit [Nonempty Y] in
/-- Fiber decomposition of `sqNorm` over `(x, D_rest)` using `coFiberEquiv`. -/
private theorem sqNorm_eq_sum_fibers' (φ : QState (COState (X × W) X Y)) :
    sqNorm φ = ∑ x : X, ∑ D_rest : {x' : X // x' ≠ x} → Option Y,
      sqNorm (fun p : W × Option Y => φ ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) := by
  rw [sqNorm, ← Equiv.sum_comp (coFiberEquiv X W Y).symm]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, coFiberEquiv, Equiv.coe_fn_symm_mk, sqNorm]
  rfl

/-- **General (non-monotone) Zhandry compressed-oracle transition-norm theorem.**
For ANY database predicate `Bad` (not necessarily monotone), if at `dbSize D ≤ k` with
`D x = none`:
* entering `Bad` from `¬ Bad` has fraction `≤ ε_enter`, and
* leaving `Bad` into `¬ Bad` has fraction `≤ ε_leave`,
then applying `compressedOracle V` to a state `ψ` supported on `dbSize ≤ k` transitions
squared norm at most `max (16 * ε_enter) (20 * ε_leave) * sqNorm ψ` from `¬ Bad` into `Bad`. -/
theorem compressedOracle_general_transition_bound {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    {k : ℕ} {ε_enter ε_leave : ℝ} (hεe : 0 ≤ ε_enter) (_hεl : 0 ≤ ε_leave)
    (hEnter : ∀ D x, dbSize D ≤ k → D x = none → ¬ Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => Bad (Function.update D x (some u))) ε_enter)
    (hLeave : ∀ D x, dbSize D ≤ k → D x = none → Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => ¬ Bad (Function.update D x (some u))) ε_leave)
    {ψ : QState (COState (X × W) X Y)}
    (hsupp : ∀ s, ψ s ≠ 0 → dbSize s.2 ≤ k) :
    normQ (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))) ≤
      Real.sqrt (max (16 * ε_enter) (20 * ε_leave)) * normQ ψ := by
  set M : ℝ := max (16 * ε_enter) (20 * ε_leave)
  have hM0 : 0 ≤ M := le_trans (by positivity : (0 : ℝ) ≤ 16 * ε_enter) (le_max_left _ _)
  have hsq : sqNorm (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))) ≤
      M * sqNorm ψ := by
    rw [sqNorm_eq_sum_fibers', sqNorm_eq_sum_fibers' ψ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D_rest _ => ?_
    set D0 : X → Option Y := extendDB x D_rest none
    let f : QState (W × Option Y) :=
      fun q => proj (fun s : COState (X × W) X Y => ¬ Bad s.2) ψ ⟨⟨x, q.1⟩, extendDB x D_rest q.2⟩
    let ψfib : QState (W × Option Y) :=
      fun q => ψ ⟨⟨x, q.1⟩, extendDB x D_rest q.2⟩
    have hf_le : sqNorm f ≤ sqNorm ψfib := by
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hB : Bad (extendDB x D_rest q.2) <;> simp [f, ψfib, proj, hB]
    by_cases hsz : dbSize D0 ≤ k
    · by_cases hBD0 : Bad D0
      · -- Case 2: `dbSize D0 ≤ k` and `Bad D0` => apply `compressedOracleFiber_unbad_bound`.
        let G : Y → Prop := fun u => ¬ Bad (Function.update D0 x (some u))
        have hG_frac : Cryptix.CertiFRI.Oracle.FractionLE G ε_leave :=
          hLeave D0 x hsz (extendDB_self x D_rest none) hBD0
        have hf0 : ∀ w, f (w, none) = 0 := fun w => by simp [f, proj, D0, hBD0]
        have hfG : ∀ w u, ¬ G u → f (w, some u) = 0 := by
          intro w u hnotG
          have hBu : Bad (extendDB x D_rest (some u)) := by
            by_contra hnb
            exact hnotG (by simpa [G, D0, update_extendDB] using hnb)
          simp [f, proj, hBu]
        have hfib_eq :
            (fun p : W × Option Y =>
              proj (fun s : COState (X × W) X Y => Bad s.2)
                (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))
                ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) =
            proj (fiberNotG G) (compressedOracleFiber (V x) f) := by
          funext ⟨w, o⟩
          have hco := compressedOracle_on_fiber V (proj (fun s => ¬ Bad s.2) ψ) x D_rest (w, o)
          dsimp only at hco
          cases o with
          | none =>
            simp only [proj, fiberNotG, ↓reduceIte, hco]
            exact ite_eq_left hBD0
          | some u =>
            have hiff : Bad (extendDB x D_rest (some u)) ↔ ¬ G u := by
              simp [G, D0, update_extendDB]
            simp only [proj, fiberNotG, hco, hiff]
            rfl
        have htr := compressedOracleFiber_unbad_bound (hV x) hG_frac f hf0 hfG
        rw [hfib_eq]
        exact htr.trans (mul_le_mul (le_max_right _ _) hf_le (sqNorm_nonneg _) hM0)
      · -- Case 3: `dbSize D0 ≤ k` and `¬ Bad D0` => apply `compressedOracleFiber_transition_bound`.
        let B : Y → Prop := fun u => Bad (Function.update D0 x (some u))
        have hB_frac : Cryptix.CertiFRI.Oracle.FractionLE B ε_enter :=
          hEnter D0 x hsz (extendDB_self x D_rest none) hBD0
        have hf_vanish : ∀ w u, B u → f (w, some u) = 0 := by
          intro w u hBu
          have hBeq : Bad (extendDB x D_rest (some u)) := by
            simpa [B, D0, update_extendDB] using hBu
          simp [f, proj, hBeq]
        have hfib_eq :
            (fun p : W × Option Y =>
              proj (fun s : COState (X × W) X Y => Bad s.2)
                (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))
                ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) =
            proj (fiberBad B) (compressedOracleFiber (V x) f) := by
          funext ⟨w, o⟩
          have hco := compressedOracle_on_fiber V (proj (fun s => ¬ Bad s.2) ψ) x D_rest (w, o)
          dsimp only at hco
          cases o with
          | none =>
            simp only [proj, fiberBad, ↓reduceIte, hco]
            exact ite_eq_right hBD0
          | some u =>
            have hiff : Bad (extendDB x D_rest (some u)) ↔ B u := by
              simp [B, D0, update_extendDB]
            simp only [proj, fiberBad, hco, hiff]
            rfl
        have htr := compressedOracleFiber_transition_bound (hV x) hB_frac f hf_vanish
        have htr_sq : sqNorm (proj (fiberBad B) (compressedOracleFiber (V x) f)) ≤
            16 * ε_enter * sqNorm f := by
          rw [← normQ_sq]
          have hsq' := pow_le_pow_left₀ (normQ_nonneg _) htr 2
          calc (normQ _) ^ 2 ≤ (4 * Real.sqrt ε_enter * normQ f) ^ 2 := hsq'
            _ = 16 * (Real.sqrt ε_enter) ^ 2 * (normQ f) ^ 2 := by ring
            _ = 16 * ε_enter * sqNorm f := by rw [Real.sq_sqrt hεe, normQ_sq]
        rw [hfib_eq]
        exact htr_sq.trans (mul_le_mul (le_max_left _ _) hf_le (sqNorm_nonneg _) hM0)
    · -- Case 1: `dbSize D0 > k` => fiber vanishes.
      have hf0 : f = 0 := by
        funext ⟨w, o⟩
        have hψ0 : ψ ⟨⟨x, w⟩, extendDB x D_rest o⟩ = 0 := by
          by_contra hne
          exact hsz ((dbSize_none_le_extend x D_rest o).trans (hsupp _ hne))
        simp [f, proj, hψ0]
      have hlhs0 :
          (fun p : W × Option Y =>
            proj (fun s : COState (X × W) X Y => Bad s.2)
              (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))
              ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) = 0 := by
        funext ⟨w, o⟩
        have hco := compressedOracle_on_fiber V (proj (fun s => ¬ Bad s.2) ψ) x D_rest (w, o)
        dsimp only at hco
        simp only [proj, hco]
        change (if Bad (extendDB x D_rest o) then compressedOracleFiber (V x) f (w, o) else 0) = 0
        rw [hf0, (isUnitary_compressedOracleFiber (hV x)).map_zero]
        simp
      rw [hlhs0, sqNorm_zero]
      exact mul_nonneg hM0 (sqNorm_nonneg _)
  calc normQ (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ)))
      = Real.sqrt (sqNorm _) := rfl
    _ ≤ Real.sqrt (M * sqNorm ψ) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt M * normQ ψ := Real.sqrt_mul hM0 _

/-- Combined QROM progress bound for a (possibly non-monotone) database bad predicate:
if at each query `k` both `16 * ε_enter k` and `20 * ε_leave k` are bounded by
`C1h * ε_rbr + C2h * (k + 1) / |D_dig|`, then after `N` queries
`measProb Bad (runAlg alg N) ≤ (2 * C1h) * N ^ 2 * ε_rbr + (2 * C2h) * N ^ 3 / |D_dig|`. -/
theorem compressed_oracle_combined_bound
    {D_dig : Type*} [Fintype D_dig] [Nonempty D_dig]
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    (hEmpty : ¬ Bad emptyDB)
    {C1h C2h ε_rbr : ℝ} (hC1h : 0 ≤ C1h) (hC2h : 0 ≤ C2h) (hε0 : 0 ≤ ε_rbr)
    (ε_enter ε_leave : ℕ → ℝ)
    (hεe : ∀ k, 0 ≤ ε_enter k) (hεl : ∀ k, 0 ≤ ε_leave k)
    (hEnter : ∀ k D x, dbSize D ≤ k → D x = none → ¬ Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => Bad (Function.update D x (some u))) (ε_enter k))
    (hLeave : ∀ k D x, dbSize D ≤ k → D x = none → Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => ¬ Bad (Function.update D x (some u))) (ε_leave k))
    (hEnter_le : ∀ k, 16 * ε_enter k ≤
      C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))
    (hLeave_le : ∀ k, 20 * ε_leave k ≤
      C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))
    (N : ℕ) :
    measProb (fun s => Bad s.2) (runAlg alg N) ≤
      (2 * C1h) * (N : ℝ) ^ 2 * ε_rbr +
      (2 * C2h) * (N : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) := by
  have hDpos : (0 : ℝ) < (Fintype.card D_dig : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℕ → ℝ := fun k =>
    Real.sqrt (C1h * ε_rbr) + Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))
  have hStep : ∀ k < N,
      normQ (proj (fun s => Bad s.2)
        (alg.oracleU k (proj (fun s => ¬ Bad s.2) (liftAdv (alg.advU k) (runAlg alg k))))) ≤
        δ k * normQ (liftAdv (alg.advU k) (runAlg alg k)) := by
    intro k _
    rw [hO k]
    have htr := compressedOracle_general_transition_bound hV Bad (k := k) (hεe k) (hεl k)
      (hEnter k) (hLeave k)
      (liftAdv_preserves_db_support (Inv := fun D => dbSize D ≤ k) (alg.hAdvU k)
        (runAlg_compressedOracle_dbSize hV alg hO k))
    have hmax_le : max (16 * ε_enter k) (20 * ε_leave k) ≤
        C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) :=
      max_le (hEnter_le k) (hLeave_le k)
    have hsqrt_le : Real.sqrt (max (16 * ε_enter k) (20 * ε_leave k)) ≤ δ k := by
      have ha : 0 ≤ C1h * ε_rbr := mul_nonneg hC1h hε0
      have hb : 0 ≤ C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) := by positivity
      have hsq : C1h * ε_rbr + C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) ≤ (δ k) ^ 2 := by
        dsimp only [δ]
        have hcross : 0 ≤ Real.sqrt (C1h * ε_rbr) *
            Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      calc Real.sqrt (max (16 * ε_enter k) (20 * ε_leave k))
          ≤ Real.sqrt ((δ k) ^ 2) := Real.sqrt_le_sqrt (hmax_le.trans hsq)
        _ = δ k := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact htr.trans (mul_le_mul_of_nonneg_right hsqrt_le (normQ_nonneg _))
  have hprog := compressed_oracle_progress_prob alg Bad hEmpty δ N hStep
  have hsplit_sum : ∑ k ∈ Finset.range N, δ k =
      (∑ _k ∈ Finset.range N, Real.sqrt (C1h * ε_rbr)) +
      (∑ k ∈ Finset.range N, Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))) :=
    Finset.sum_add_distrib
  have h2sq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a - b)]
  have hterm1 : (∑ _k ∈ Finset.range N, Real.sqrt (C1h * ε_rbr)) ^ 2 = C1h * (N : ℝ) ^ 2 * ε_rbr := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (mul_nonneg hC1h hε0)]
    ring
  have hterm2 := sum_sqrt_succ_sq_le (Ycard := (Fintype.card D_dig : ℝ)) hC2h hDpos N
  calc measProb (fun s => Bad s.2) (runAlg alg N)
      ≤ (∑ k ∈ Finset.range N, δ k) ^ 2 := hprog
    _ ≤ 2 * (∑ _k ∈ Finset.range N, Real.sqrt (C1h * ε_rbr)) ^ 2 +
        2 * (∑ k ∈ Finset.range N,
          Real.sqrt (C2h * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))) ^ 2 := by
        rw [hsplit_sum]; exact h2sq _ _
    _ ≤ 2 * (C1h * (N : ℝ) ^ 2 * ε_rbr) + 2 * (C2h * (N : ℝ) ^ 3 / (Fintype.card D_dig : ℝ)) :=
        add_le_add (le_of_eq (by rw [hterm1])) (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
    _ = (2 * C1h) * (N : ℝ) ^ 2 * ε_rbr + (2 * C2h) * (N : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) := by
        ring

end UnbadFiber

/-! ## Part 2: Topological Sort of Acyclic Finite Lists -/

section TopoSort

/-- Every nonempty finite list equipped with an acyclic relation `R` contains a minimal element
(one with no incoming `R`-edge from within the list). -/
private theorem exists_minimal_of_acyclic {α : Type*} [DecidableEq α]
    (R : α → α → Prop) (l : List α) (hne : l ≠ [])
    (hacyc : ∀ a, ¬ Relation.TransGen (fun x y => x ∈ l ∧ y ∈ l ∧ R x y) a a) :
    ∃ a ∈ l, ∀ b ∈ l, ¬ R b a := by
  by_contra hno
  push Not at hno
  -- Every element in `l` has a predecessor in `l`; build an infinite backward chain.
  have hpred : ∀ p : {x : α // x ∈ l}, ∃ q : {x : α // x ∈ l}, R q.1 p.1 := fun ⟨a, ha⟩ => by
    obtain ⟨b, hb, hba⟩ := hno a ha
    exact ⟨⟨b, hb⟩, hba⟩
  obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil l hne
  let step : {x : α // x ∈ l} → {x : α // x ∈ l} := fun p => Classical.choose (hpred p)
  have hstep : ∀ p, R (step p).1 p.1 := fun p => Classical.choose_spec (hpred p)
  let chain : ℕ → {x : α // x ∈ l} := fun n => step^[n] ⟨a₀, ha₀⟩
  have hchain_step : ∀ n, Relation.TransGen (fun x y => x ∈ l ∧ y ∈ l ∧ R x y)
      (chain (n + 1)).1 (chain n).1 := fun n => by
    refine Relation.TransGen.single ⟨(chain (n + 1)).2, (chain n).2, ?_⟩
    simpa [chain, Function.iterate_succ_apply'] using hstep (chain n)
  have hchain_lt : ∀ i j, i < j →
      Relation.TransGen (fun x y => x ∈ l ∧ y ∈ l ∧ R x y) (chain j).1 (chain i).1 := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
      · exact hchain_step i
      · exact (hchain_step j).trans (ih hlt)
  -- Pigeonhole on `Fin (l.toFinset.card + 1) → l.toFinset`.
  let g : Fin (l.toFinset.card + 1) → {x : α // x ∈ l.toFinset} :=
    fun k => ⟨(chain k.val).1, List.mem_toFinset.mpr (chain k.val).2⟩
  have hcard : Fintype.card {x : α // x ∈ l.toFinset} < Fintype.card (Fin (l.toFinset.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hval : (chain i.val).1 = (chain j.val).1 := by
    simpa [g] using congrArg Subtype.val heq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hcyc := hchain_lt i.val j.val hlt
    rw [hval] at hcyc
    exact hacyc _ hcyc
  · have hcyc := hchain_lt j.val i.val hgt
    rw [← hval] at hcyc
    exact hacyc _ hcyc

/-- Every `Nodup` list with an acyclic relation `R` admits a permutation `l'` with no backward
`R`-edges: whenever `l' = l₁ ++ e :: l₂` and `e' ∈ l₁`, `¬ R e e'`. -/
theorem exists_topoSort_of_acyclic {α : Type*} [DecidableEq α]
    (R : α → α → Prop) :
    ∀ (l : List α), l.Nodup →
      (∀ a, ¬ Relation.TransGen (fun x y => x ∈ l ∧ y ∈ l ∧ R x y) a a) →
      ∃ l' : List α, l'.Perm l ∧ ∀ l₁ e l₂, l' = l₁ ++ e :: l₂ → ∀ e' ∈ l₁, ¬ R e e' := by
  intro l
  induction hlen : l.length generalizing l with
  | zero =>
    intro _ _
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hlen
    refine ⟨[], List.Perm.refl [], ?_⟩
    intro l₁ e l₂ heq
    cases l₁ <;> simp at heq
  | succ n ih =>
    intro hnodup hacyc
    have hne : l ≠ [] := fun h => by simp [h] at hlen
    obtain ⟨a, ha, hmin⟩ := exists_minimal_of_acyclic R l hne hacyc
    let rest := l.erase a
    have hperm_a : (a :: rest).Perm l := (List.perm_cons_erase ha).symm
    have hrest_sub : ∀ x ∈ rest, x ∈ l := fun x hx => List.mem_of_mem_erase hx
    have hrest_len : rest.length = n := by
      have h1 := hperm_a.length_eq
      simp only [List.length_cons, hlen] at h1
      omega
    have hrest_nodup : rest.Nodup := (hperm_a.nodup_iff.mpr hnodup).of_cons
    have hrest_acyc : ∀ x, ¬ Relation.TransGen (fun u v => u ∈ rest ∧ v ∈ rest ∧ R u v) x x := by
      intro x htx
      exact hacyc x (Relation.TransGen.mono
        (fun u v ⟨hu, hv, huv⟩ => ⟨hrest_sub u hu, hrest_sub v hv, huv⟩) x x htx)
    obtain ⟨rest', hperm_rest, htopo_rest⟩ := ih rest hrest_len hrest_nodup hrest_acyc
    refine ⟨a :: rest', (List.Perm.cons a hperm_rest).trans hperm_a, ?_⟩
    intro l₁ e l₂ heq e' he'
    cases l₁ with
    | nil => cases he'
    | cons hd tl =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      rcases List.mem_cons.mp he' with rfl | htl
      · have he_mem : e ∈ rest' := by rw [htail]; simp
        exact hmin e (hrest_sub e (hperm_rest.subset he_mem))
      · exact htopo_rest tl e l₂ htail e' htl

end TopoSort

/-! ## Part 3: Database-to-Log Bridge for `STAnsSponge` (`SpongeDbBridge`) -/

section SpongeBridge

variable {F EF D_dig K : Type} {fslots slots width : ℕ} {X Y : Type}

/-- Syntactic bridge connecting a finite compressed-oracle query/answer space `(X, Y)` to
the incremental-sponge + Merkle hash oracle `STAnsSponge F EF D_dig K fslots slots width`.

Every field is purely syntactic and independent of the runtime database `D : X → Option Y`:
* `decQuery` partially decodes a finite compressed-oracle query `x : X` as a `SpongeQuery`
  (injectively on `some`, as in any bounded-length query domain);
* `obs` extracts the output digest (`nextState` for `.chal`, hash digest for `.other`);
* `extractChal` extracts the multi-slot tensor challenge from a compressed-oracle answer `y`. -/
structure SpongeDbBridge (F EF D_dig K : Type) (fslots slots width : ℕ) (X Y : Type) where
  decQuery : X → Option (SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig))
  decQuery_inj : ∀ {x₁ x₂ q}, decQuery x₁ = some q → decQuery x₂ = some q → x₁ = x₂
  obs : X → Y → Option D_dig
  extractChal : Y → UTensorAns K fslots slots width

/-- Decode a single compressed-oracle `(x, y)` pair into a `STAnsSponge` log entry. -/
def SpongeDbBridge.decodeEntry
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y) (x : X) (y : Y) :
    Option (Sigma (STAnsSponge F EF D_dig K fslots slots width)) :=
  match bridge.decQuery x, bridge.obs x y with
  | some (.chal i prev m), some next => some ⟨.chal i prev m, (next, bridge.extractChal y)⟩
  | some (.other hq), some d => some ⟨.other hq, d⟩
  | _, _ => none

/-- Input digests referenced by a compressed-oracle query `x` (at most `2` digests per query:
`prev` + at most 1 Merkle root for `.chal`; `[a, b]` for `.other (.node a b)`; `[]` for `.rows`). -/
def SpongeDbBridge.inDigests
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y) (r : ℕ) (x : X) : List D_dig :=
  match bridge.decQuery x with
  | some (.chal i prev m) => prev :: (if i < r then spongeStepDigests i m else [])
  | some (.other (.node a b)) => [a, b]
  | some (.other (.rows _)) => []
  | none => []

theorem SpongeDbBridge.length_inDigests_le
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y) (r : ℕ) (x : X) :
    (bridge.inDigests r x).length ≤ 2 := by
  unfold SpongeDbBridge.inDigests
  cases h : bridge.decQuery x with
  | none => simp
  | some q =>
    cases q with
    | chal i prev m =>
      simp only [List.length_cons]
      split_ifs
      · have := length_spongeStepDigests_le_one (F := F) (EF := EF) i m; omega
      · simp
    | other hq =>
      cases hq <;> simp

/-- Output digest of a `STAnsSponge` log entry (`next` for `.chal`, hash digest for `.other`). -/
def spongeEntryOut (e : Sigma (STAnsSponge F EF D_dig K fslots slots width)) : D_dig :=
  match e with
  | ⟨.chal _ _ _, (next, _)⟩ => next
  | ⟨.other _, d⟩ => d

/-- Input digests of a `STAnsSponge` log entry. -/
def spongeEntryIn (r : ℕ) (e : Sigma (STAnsSponge F EF D_dig K fslots slots width)) : List D_dig :=
  match e with
  | ⟨.chal i prev m, _⟩ => prev :: (if i < r then spongeStepDigests i m else [])
  | ⟨.other (.node a b), _⟩ => [a, b]
  | ⟨.other (.rows _), _⟩ => []

theorem SpongeDbBridge.decodeEntry_fst
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y) {x : X} {y : Y}
    {e : Sigma (STAnsSponge F EF D_dig K fslots slots width)}
    (h : bridge.decodeEntry x y = some e) :
    bridge.decQuery x = some e.1 := by
  unfold SpongeDbBridge.decodeEntry at h
  cases hq : bridge.decQuery x with
  | none => simp [hq] at h
  | some q =>
    cases hobs : bridge.obs x y with
    | none => cases q <;> simp [hq, hobs] at h
    | some d =>
      cases q with
      | chal i prev m =>
        simp only [hq, hobs, Option.some.injEq] at h
        subst h; rfl
      | other hq' =>
        simp only [hq, hobs, Option.some.injEq] at h
        subst h; rfl

theorem SpongeDbBridge.decodeEntry_obs
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y) {x : X} {y : Y}
    {e : Sigma (STAnsSponge F EF D_dig K fslots slots width)}
    (h : bridge.decodeEntry x y = some e) :
    bridge.obs x y = some (spongeEntryOut e) := by
  unfold SpongeDbBridge.decodeEntry at h
  cases hq : bridge.decQuery x with
  | none => simp [hq] at h
  | some q =>
    cases hobs : bridge.obs x y with
    | none => cases q <;> simp [hq, hobs] at h
    | some d =>
      cases q with
      | chal i prev m =>
        simp only [hq, hobs, Option.some.injEq] at h
        subst h; rfl
      | other hq' =>
        simp only [hq, hobs, Option.some.injEq] at h
        subst h; rfl

theorem SpongeDbBridge.decodeEntry_inDigests
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y) (r : ℕ) {x : X} {y : Y}
    {e : Sigma (STAnsSponge F EF D_dig K fslots slots width)}
    (h : bridge.decodeEntry x y = some e) :
    bridge.inDigests r x = spongeEntryIn r e := by
  have hq := bridge.decodeEntry_fst h
  unfold SpongeDbBridge.inDigests spongeEntryIn
  rw [hq]
  cases e with
  | mk q ans =>
    cases q with
    | chal i prev m => rfl
    | other hq' => cases hq' <;> rfl

/-- Extract the canonical `STAnsSponge` log from a compressed-oracle database `D : X → Option Y`. -/
noncomputable def SpongeDbBridge.dbLog [Fintype X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y) (D : X → Option Y) :
    Log (STAnsSponge F EF D_dig K fslots slots width) :=
  (Finset.univ : Finset X).toList.filterMap fun x => (D x).bind (bridge.decodeEntry x)

theorem SpongeDbBridge.mem_dbLog_iff [Fintype X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y) (D : X → Option Y)
    (e : Sigma (STAnsSponge F EF D_dig K fslots slots width)) :
    e ∈ bridge.dbLog D ↔ ∃ x y, D x = some y ∧ bridge.decodeEntry x y = some e := by
  simp only [SpongeDbBridge.dbLog, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
    true_and, Option.bind_eq_some_iff]

/-- Helper: `filterMap` preserves `Nodup` after projection `g` when `g ∘ f` is injective. -/
private theorem nodup_map_filterMap_of_inj {α β γ : Type*} {xs : List α} (hnd : xs.Nodup)
    (f : α → Option β) (g : β → γ)
    (hinj : ∀ a₁ a₂ b₁ b₂, f a₁ = some b₁ → f a₂ = some b₂ → g b₁ = g b₂ → a₁ = a₂) :
    ((xs.filterMap f).map g).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2
    simp only [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih'
    | some b =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b', hb', hgb⟩ := hmem
      rw [List.mem_filterMap] at hb'
      obtain ⟨a', ha', hfa'⟩ := hb'
      have heq : a = a' := hinj a a' b b' hfa hfa' hgb.symm
      exact hnd.1 (heq ▸ ha')

theorem SpongeDbBridge.nodup_map_fst_dbLog [Fintype X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y) (D : X → Option Y) :
    ((bridge.dbLog D).map Sigma.fst).Nodup := by
  refine nodup_map_filterMap_of_inj (Finset.nodup_toList _)
    (fun x => (D x).bind (bridge.decodeEntry x)) Sigma.fst ?_
  intro x₁ x₂ e₁ e₂ h₁ h₂ hfst
  rw [Option.bind_eq_some_iff] at h₁ h₂
  obtain ⟨y₁, _, hd₁⟩ := h₁
  obtain ⟨y₂, _, hd₂⟩ := h₂
  exact bridge.decQuery_inj (bridge.decodeEntry_fst hd₁) (hfst ▸ bridge.decodeEntry_fst hd₂)

/-- In any log with distinct keys (`(l.map Sigma.fst).Nodup`), `dlookup` agrees with membership. -/
theorem dlookup_eq_some_iff_of_nodup_fst {Q : Type*} [DecidableEq Q] {A : Q → Type*}
    {l : List (Sigma A)} (hnd : (l.map Sigma.fst).Nodup) {q : Q} {a : A q} :
    l.dlookup q = some a ↔ (⟨q, a⟩ : Sigma A) ∈ l := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hd with ⟨q', a'⟩
    by_cases hqq' : q = q'
    · subst hqq'
      simp only [List.dlookup_cons_eq, Option.some.injEq, List.mem_cons, Sigma.mk.injEq,
        heq_eq_eq, true_and]
      constructor
      · intro h; exact Or.inl h.symm
      · rintro (rfl | hmem)
        · rfl
        · exfalso
          exact hnd.1 (List.mem_map.mpr ⟨⟨q, a⟩, hmem, rfl⟩)
    · rw [List.dlookup_cons_ne _ _ hqq', ih hnd.2]
      simp only [List.mem_cons, Sigma.mk.injEq]
      exact ⟨fun h => Or.inr h, fun h => h.resolve_left fun ⟨heq, _⟩ => hqq' heq⟩

/-- Permuting a `Nodup`-keyed log preserves `dlookup` at every query. -/
theorem dlookup_perm_eq {Q : Type*} [DecidableEq Q] {A : Q → Type*}
    {l₁ l₂ : List (Sigma A)} (hperm : l₁.Perm l₂) (hnd₂ : (l₂.map Sigma.fst).Nodup) (q : Q) :
    l₁.dlookup q = l₂.dlookup q := by
  have hnd₁ : (l₁.map Sigma.fst).Nodup := (hperm.map Sigma.fst).nodup_iff.mpr hnd₂
  cases h₁ : l₁.dlookup q with
  | some a =>
    symm
    exact (dlookup_eq_some_iff_of_nodup_fst hnd₂).mpr
      (hperm.subset ((dlookup_eq_some_iff_of_nodup_fst hnd₁).mp h₁))
  | none =>
    cases h₂ : l₂.dlookup q with
    | none => rfl
    | some a =>
      have hmem₁ : (⟨q, a⟩ : Sigma A) ∈ l₁ :=
        hperm.symm.subset ((dlookup_eq_some_iff_of_nodup_fst hnd₂).mp h₂)
      have := (dlookup_eq_some_iff_of_nodup_fst hnd₁).mpr hmem₁
      rw [h₁] at this
      cases this

/-- Two logs with identical `dlookup` on `.other` hash queries define identical `spongeCommittedRow`. -/
theorem spongeCommittedRow_congr_dlookup
    {Msg : Type} {Chal : ℕ → Type} {T D : Type}
    [DecidableEq (SpongeQuery Msg D (HashQuery T D))]
    {l₁ l₂ : Log (SpongeMerkleAnswer Msg Chal T D)}
    (h : ∀ q : HashQuery T D, l₁.dlookup (.other q) = l₂.dlookup (.other q)) :
    spongeCommittedRow l₁ = spongeCommittedRow l₂ := by
  have hhasher : spongeLogHasher l₁ = spongeLogHasher l₂ := by
    have hlu : spongeHashLookup l₁ = spongeHashLookup l₂ := funext h
    simp only [spongeLogHasher, hlu]
  funext root dims m i
  unfold spongeCommittedRow SpongeShowsRow SpongeOpens
  rw [hhasher]

/-- `SpongeDbBridge.dbLog` is monotone when populating a previously `none` entry. -/
theorem SpongeDbBridge.dbLog_subset_update [Fintype X] [DecidableEq X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    {D : X → Option Y} {x : X} (hx : D x = none) (u : Y) :
    bridge.dbLog D ⊆ bridge.dbLog (Function.update D x (some u)) := by
  intro e he
  rw [bridge.mem_dbLog_iff] at he ⊢
  obtain ⟨x', y', hDx', hdec⟩ := he
  have hne : x' ≠ x := by rintro rfl; rw [hx] at hDx'; cases hDx'
  exact ⟨x', y', by rwa [Function.update_of_ne hne], hdec⟩

/-! ### Database Bad Events (`DbHasInitHit`, `DbHasCycle`, `DbHasDigestBad`, `DbHasSpongeFlip`) -/

/-- A compressed database `D` hits the fixed initial sponge state `s₀`. -/
def DbHasInitHit {X Y D_dig : Type*} (s₀ : D_dig) (obs : X → Y → Option D_dig)
    (D : X → Option Y) : Prop :=
  ∃ x y, D x = some y ∧ obs x y = some s₀

/-- Directed dependency edge `x₁ → x₂` in database `D`: `x₁` and `x₂` are populated and
`x₁`'s output digest is an input digest of `x₂`. -/
def DbDep {X Y D_dig : Type*} (inDigests : X → List D_dig) (obs : X → Y → Option D_dig)
    (D : X → Option Y) (x₁ x₂ : X) : Prop :=
  (D x₂).isSome ∧ ∃ y₁ z, D x₁ = some y₁ ∧ obs x₁ y₁ = some z ∧ z ∈ inDigests x₂

/-- A compressed database `D` contains a directed digest dependency cycle. -/
def DbHasCycle {X Y D_dig : Type*} (inDigests : X → List D_dig) (obs : X → Y → Option D_dig)
    (D : X → Option Y) : Prop :=
  ∃ x, Relation.TransGen (DbDep inDigests obs D) x x

/-- Combined digest bad event on a compressed database `D`:
digest collision, initial-state hit, or digest dependency cycle. -/
def DbHasDigestBad {X Y D_dig : Type*} (s₀ : D_dig) (inDigests : X → List D_dig)
    (obs : X → Y → Option D_dig) (D : X → Option Y) : Prop :=
  DbHasCollision obs D ∨ DbHasInitHit s₀ obs D ∨ DbHasCycle inDigests obs D

theorem not_dbHasDigestBad_emptyDB {X Y D_dig : Type*} (s₀ : D_dig)
    (inDigests : X → List D_dig) (obs : X → Y → Option D_dig) :
    ¬ DbHasDigestBad s₀ inDigests obs (emptyDB (X := X) (Y := Y)) := by
  rintro (hcol | hinit | hcyc)
  · exact not_dbHasCollision_emptyDB obs hcol
  · rcases hinit with ⟨x, y, h, _⟩
    simp [emptyDB] at h
  · rcases hcyc with ⟨x, htx⟩
    cases htx with
    | single h => exact absurd h.1 (by simp [emptyDB])
    | tail _ h => exact absurd h.1 (by simp [emptyDB])

theorem dbHasDigestBad_mono {X Y D_dig : Type*} [DecidableEq X]
    (s₀ : D_dig) (inDigests : X → List D_dig) (obs : X → Y → Option D_dig)
    {D : X → Option Y} {x : X} (hx : D x = none) (u : Y)
    (h : DbHasDigestBad s₀ inDigests obs D) :
    DbHasDigestBad s₀ inDigests obs (Function.update D x (some u)) := by
  rcases h with hcol | hinit | hcyc
  · left
    rcases hcol with ⟨x₁, x₂, hne, y₁, y₂, z, h1, h2, ho1, ho2⟩
    have hx1 : x₁ ≠ x := by rintro rfl; rw [hx] at h1; cases h1
    have hx2 : x₂ ≠ x := by rintro rfl; rw [hx] at h2; cases h2
    exact ⟨x₁, x₂, hne, y₁, y₂, z,
      by rwa [Function.update_of_ne hx1], by rwa [Function.update_of_ne hx2], ho1, ho2⟩
  · right; left
    rcases hinit with ⟨x', y', hDx', ho⟩
    have hx' : x' ≠ x := by rintro rfl; rw [hx] at hDx'; cases hDx'
    exact ⟨x', y', by rwa [Function.update_of_ne hx'], ho⟩
  · right; right
    rcases hcyc with ⟨a, hta⟩
    refine ⟨a, Relation.TransGen.mono (fun u' v' huv => ?_) a a hta⟩
    obtain ⟨hv_some, y₁, z, hu_eq, ho, hz⟩ := huv
    have hune : u' ≠ x := by rintro rfl; rw [hx] at hu_eq; cases hu_eq
    have hvne : v' ≠ x := by rintro rfl; rw [hx] at hv_some; simp at hv_some
    exact ⟨by rwa [Function.update_of_ne hvne], y₁, z,
      by rwa [Function.update_of_ne hune], ho, hz⟩

/-- A compressed database `D` contains an incremental-sponge RBR state-flipping challenge entry
for `doomed` along the canonical log `bridge.dbLog D`. -/
def DbHasSpongeFlip
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
    [DecidableEq F] [DecidableEq EF] [Fintype X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (s₀ : D_dig) (r : ℕ)
    (doomed : ∀ i, Transcript (SpongeStarkIMsg F EF D_dig K) (UTensorChal K fslots slots width) i → Prop)
    (D : X → Option Y) : Prop :=
  let l := bridge.dbLog D
  ∃ (i : ℕ) (prev next : D_dig) (m : SpongeStarkMsg F EF D_dig)
    (c : UTensorAns K fslots slots width),
    (⟨.chal i prev m, (next, c)⟩ : Sigma (STAnsSponge F EF D_dig K fslots slots width)) ∈ l ∧
    i < r ∧
    ∃ t : Transcript (SpongeStarkMsg F EF D_dig) (UTensorChal K fslots slots width) i,
      SpongeSupports s₀ l t prev ∧
      (∀ t' : Transcript (SpongeStarkMsg F EF D_dig) (UTensorChal K fslots slots width) i,
        SpongeSupports s₀ l t' prev → t' = t) ∧
      doomed i (t.mapIdx (interpTensorSponge r l)) ∧
      ¬ doomed (i + 1) ((t.mapIdx (interpTensorSponge r l)).snoc (interpTensorSponge r l i m) c)

/-- Combined incremental-sponge database bad event: digest badness (collision, init-hit,
or dependency cycle) OR an RBR state flip. -/
def DbHasSpongeBad
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
    [DecidableEq F] [DecidableEq EF] [Fintype X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (s₀ : D_dig) (r : ℕ)
    (doomed : ∀ i, Transcript (SpongeStarkIMsg F EF D_dig K) (UTensorChal K fslots slots width) i → Prop)
    (D : X → Option Y) : Prop :=
  DbHasDigestBad s₀ (bridge.inDigests r) bridge.obs D ∨
    DbHasSpongeFlip bridge s₀ r doomed D

theorem not_dbHasSpongeBad_emptyDB
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
    [DecidableEq F] [DecidableEq EF] [Fintype X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (s₀ : D_dig) (r : ℕ)
    (doomed : ∀ i, Transcript (SpongeStarkIMsg F EF D_dig K) (UTensorChal K fslots slots width) i → Prop) :
    ¬ DbHasSpongeBad bridge s₀ r doomed (emptyDB (X := X) (Y := Y)) := by
  rintro (hdig | hfl)
  · exact not_dbHasDigestBad_emptyDB s₀ (bridge.inDigests r) bridge.obs hdig
  · rcases hfl with ⟨i, prev, next, m, c, hmem, _⟩
    rw [bridge.mem_dbLog_iff] at hmem
    rcases hmem with ⟨x, y, h, _⟩
    simp [emptyDB] at h

/-- **Database-to-Log Bridge Theorem (`goodLogSponge_of_not_dbBad`).**
If a compressed-oracle database `D` has no digest bad event (`DbHasDigestBad`) and no sponge
RBR flip (`DbHasSpongeFlip`) for `collapseDoomed doomedL`, then there exists a topologically
sorted permutation `l'` of `bridge.dbLog D` with identical `dlookup` and `spongeCommittedRow`
satisfying **`GoodLogSponge doomedL s₀ r l'`**. -/
theorem goodLogSponge_of_not_dbBad
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
    [DecidableEq F] [DecidableEq EF] [Fintype X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (doomedL : List (IMsg F EF D_dig K) → List (UTensorAns K fslots slots width) → Prop)
    (s₀ : D_dig) (r : ℕ) (D : X → Option Y)
    (hno : ¬ DbHasSpongeBad bridge s₀ r (collapseDoomed doomedL) D) :
    ∃ l' : Log (STAnsSponge F EF D_dig K fslots slots width),
      l'.Perm (bridge.dbLog D) ∧
      (∀ q, l'.dlookup q = (bridge.dbLog D).dlookup q) ∧
      spongeCommittedRow l' = spongeCommittedRow (bridge.dbLog D) ∧
      GoodLogSponge doomedL s₀ r l' := by
  classical
  have hnoCol : ¬ DbHasCollision bridge.obs D := fun h => hno (.inl (.inl h))
  have hnoInit : ¬ DbHasInitHit s₀ bridge.obs D := fun h => hno (.inl (.inr (.inl h)))
  have hnoCyc : ¬ DbHasCycle (bridge.inDigests r) bridge.obs D := fun h => hno (.inl (.inr (.inr h)))
  have hnoFlip : ¬ DbHasSpongeFlip bridge s₀ r (collapseDoomed doomedL) D := fun h => hno (.inr h)
  set l := bridge.dbLog D
  have hndFst : (l.map Sigma.fst).Nodup := bridge.nodup_map_fst_dbLog D
  have hnd : l.Nodup := List.Nodup.of_map Sigma.fst hndFst
  let R : Sigma (STAnsSponge F EF D_dig K fslots slots width) →
      Sigma (STAnsSponge F EF D_dig K fslots slots width) → Prop :=
    fun e₁ e₂ => spongeEntryOut e₁ ∈ spongeEntryIn r e₂
  -- Acyclicity of `R` on `l` follows from `¬ DbHasCycle`.
  have hacyc : ∀ a, ¬ Relation.TransGen (fun u v => u ∈ l ∧ v ∈ l ∧ R u v) a a := by
    have hlift : ∀ {a b}, Relation.TransGen (fun u v => u ∈ l ∧ v ∈ l ∧ R u v) a b →
        ∀ x₁ y₁ x₂ y₂, D x₁ = some y₁ → bridge.decodeEntry x₁ y₁ = some a →
          D x₂ = some y₂ → bridge.decodeEntry x₂ y₂ = some b →
          Relation.TransGen (DbDep (bridge.inDigests r) bridge.obs D) x₁ x₂ := by
      intro a b htr
      induction htr with
      | single h =>
        intro x₁ y₁ x₂ y₂ hD1 hd1 hD2 hd2
        refine Relation.TransGen.single ⟨by simp [hD2], y₁, spongeEntryOut _, hD1,
          bridge.decodeEntry_obs hd1, ?_⟩
        rw [bridge.decodeEntry_inDigests r hd2]
        exact h.2.2
      | @tail b' c' _ hbc ih =>
        intro x₁ y₁ x₃ y₃ hD1 hd1 hD3 hd3
        obtain ⟨x₂, y₂, hD2, hd2⟩ := (bridge.mem_dbLog_iff D b').mp hbc.1
        have hstep : DbDep (bridge.inDigests r) bridge.obs D x₂ x₃ :=
          ⟨by simp [hD3], y₂, spongeEntryOut b', hD2, bridge.decodeEntry_obs hd2, by
            rw [bridge.decodeEntry_inDigests r hd3]; exact hbc.2.2⟩
        exact (ih x₁ y₁ x₂ y₂ hD1 hd1 hD2 hd2).tail hstep
    intro a ha
    have ha_mem : a ∈ l := by
      cases ha with
      | single h => exact h.1
      | tail _ h => exact h.2.1
    obtain ⟨x, y, hDx, hdx⟩ := (bridge.mem_dbLog_iff D a).mp ha_mem
    exact hnoCyc ⟨x, hlift ha x y x y hDx hdx hDx hdx⟩
  obtain ⟨l', hperm, htopo⟩ := exists_topoSort_of_acyclic R l hnd hacyc
  have hlu : ∀ q, l'.dlookup q = l.dlookup q := dlookup_perm_eq hperm hndFst
  have hcom : spongeCommittedRow l' = spongeCommittedRow l :=
    spongeCommittedRow_congr_dlookup fun q => hlu (.other q)
  have hndFst' : (l'.map Sigma.fst).Nodup := (hperm.map Sigma.fst).nodup_iff.mpr hndFst
  -- Helper: two entries in `l'` at different positions cannot have the same output digest.
  have hno_same_out : ∀ {l₁ l₂} {e e' : Sigma (STAnsSponge F EF D_dig K fslots slots width)},
      l' = l₁ ++ e :: l₂ → e' ∈ l₁ → spongeEntryOut e ≠ spongeEntryOut e' := by
    intro l₁ l₂ e e' hsplit he' hout
    have hne_fst : e.1 ≠ e'.1 := by
      rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hndFst'
      intro heq
      have hm1 : e.1 ∈ l₁.map Sigma.fst := List.mem_map.mpr ⟨e', he', heq.symm⟩
      exact hndFst'.2.2 e.1 hm1 e.1 List.mem_cons_self rfl
    have he_mem : e ∈ l := hperm.subset (by rw [hsplit]; simp)
    have he'_mem : e' ∈ l := hperm.subset (by rw [hsplit]; simp [he'])
    obtain ⟨x₁, y₁, hD1, hd1⟩ := (bridge.mem_dbLog_iff D e).mp he_mem
    obtain ⟨x₂, y₂, hD2, hd2⟩ := (bridge.mem_dbLog_iff D e').mp he'_mem
    have hne_x : x₁ ≠ x₂ := by
      rintro rfl
      have h1 := bridge.decodeEntry_fst hd1
      have h2 := bridge.decodeEntry_fst hd2
      rw [h1, Option.some.injEq] at h2
      exact hne_fst h2
    exact hnoCol ⟨x₁, x₂, hne_x, y₁, y₂, spongeEntryOut e, hD1, hD2,
      bridge.decodeEntry_obs hd1, by rw [hout]; exact bridge.decodeEntry_obs hd2⟩
  -- Helper: no entry in `l'` outputs `s₀`.
  have hno_s0 : ∀ {e : Sigma (STAnsSponge F EF D_dig K fslots slots width)},
      e ∈ l' → spongeEntryOut e ≠ s₀ := by
    intro e he hout
    obtain ⟨x, y, hDx, hdx⟩ := (bridge.mem_dbLog_iff D e).mp (hperm.subset he)
    exact hnoInit ⟨x, y, hDx, by rw [← hout]; exact bridge.decodeEntry_obs hdx⟩
  -- Conjunct 2 of `GoodLogSponge`: `¬ HasBad (JointHit s₀ spongeStepDigests r) l'`.
  have hnoJoint : ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF)) r) l' := by
    intro hbad
    obtain ⟨l₁, e, l₂, hsplit, hhit⟩ := hasBad_iff.mp hbad
    rcases e with ⟨q, ans⟩
    cases q with
    | chal i prev m =>
      rcases ans with ⟨next, c⟩
      rcases hhit with rfl | ⟨e', he', hs⟩
      · exact hno_s0 (e := ⟨.chal i prev m, (next, c)⟩) (by rw [hsplit]; simp) rfl
      · rcases e' with ⟨q', ans'⟩
        cases q' with
        | other hq' => simp [spongeStates] at hs
        | chal i' prev' m' =>
          rcases ans' with ⟨next', c'⟩
          simp only [spongeStates, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact htopo l₁ ⟨.chal i prev m, (next, c)⟩ l₂ hsplit
              ⟨.chal i' next m', (next', c')⟩ he' (by simp [R, spongeEntryOut, spongeEntryIn])
          · exact hno_same_out hsplit he' rfl
    | other hq =>
      obtain ⟨e', he', hd⟩ := hhit
      rcases List.mem_append.mp hd with hchal | hhash
      · rcases e' with ⟨q', ans'⟩
        cases q' with
        | other _ => cases hchal
        | chal i' prev' m' =>
          simp only [spongeChalDigests] at hchal
          split_ifs at hchal with hi'
          · exact htopo l₁ ⟨.other hq, ans⟩ l₂ hsplit ⟨.chal i' prev' m', ans'⟩ he'
              (by simp [R, spongeEntryOut, spongeEntryIn, hi', hchal])
          · cases hchal
      · rcases e' with ⟨q', ans'⟩
        cases q' with
        | chal _ _ _ => cases hhash
        | other hq' =>
          cases hq' with
          | rows xs =>
            exact hno_same_out hsplit he' (List.mem_singleton.mp hhash)
          | node a b =>
            rcases List.mem_cons.mp hhash with rfl | hhash
            · exact htopo l₁ ⟨.other hq, ans⟩ l₂ hsplit ⟨.other (.node ans b), ans'⟩ he'
                (by change ans ∈ [ans, b]; exact List.mem_cons_self)
            · rcases List.mem_cons.mp hhash with rfl | hhash
              · exact htopo l₁ ⟨.other hq, ans⟩ l₂ hsplit ⟨.other (.node a ans), ans'⟩ he'
                  (by change ans ∈ [a, ans]; exact List.mem_cons_of_mem a List.mem_cons_self)
              · exact hno_same_out hsplit he' (List.mem_singleton.mp hhash)
  -- Conjunct 1 of `GoodLogSponge`: `¬ HasBad (SpongeInterpFlips ...) l'`.
  have hnoFlips : ¬ HasBad (SpongeInterpFlips s₀ r (collapseDoomed doomedL) (interpTensorSponge r)) l' := by
    intro hbad
    obtain ⟨l₁, e, l₂, hsplit, hfl⟩ := hasBad_iff.mp hbad
    rcases e with ⟨q, ans⟩
    cases q with
    | other _ => exact hfl
    | chal i prev m =>
      rcases ans with ⟨next, c⟩
      obtain ⟨hi, t, hsup₁, _, hdoom₁, hnd₁⟩ := hfl
      have hsponge' : ¬ HasBad (SpongeHit s₀) l' := fun h =>
        hnoJoint (h.imp fun _ _ _ => jointHit_of_spongeHit)
      have hmerkle' : ¬ HasBad (SpongeMerkleHit (spongeStepDigests (F := F) (EF := EF)) r) l' := fun h =>
        hnoJoint (h.imp fun _ _ _ => jointHit_of_spongeMerkleHit)
      have hset := spongeSettles_interpTensorSponge (F := F) (EF := EF) (D := D_dig) (K := K)
        (fslots := fslots) (slots := slots) (width := width) r
      let e₀ : Sigma (STAnsSponge F EF D_dig K fslots slots width) := ⟨.chal i prev m, (next, c)⟩
      have hno_merkle_from :
          ¬ HasBadFrom (SpongeMerkleHit (spongeStepDigests (F := F) (EF := EF)) r)
            (l₁ ++ [e₀]).length ((l₁ ++ [e₀]) ++ l₂) := fun h =>
        hmerkle' (by
          have hb := h.hasBad
          rwa [List.append_assoc, List.singleton_append, ← hsplit] at hb)
      have hinterp_prev : ∀ j m', t.msgs[j]? = some m' →
          interpTensorSponge r l' j m' = interpTensorSponge r l₁ j m' := by
        intro j m' hj
        have hment₁ : SpongeMentions l₁ j m' := hsup₁.mentions j m' hj
        have hment : SpongeMentions (l₁ ++ [e₀]) j m' := hment₁.of_prefix (List.prefix_append l₁ _)
        rw [hsplit, ← List.singleton_append, ← List.append_assoc]
        exact (hset.interp_append hno_merkle_from hment).trans (hset.chal l₁ prev m (next, c) j m')
      have hmap : t.mapIdx (interpTensorSponge r l') = t.mapIdx (interpTensorSponge r l₁) :=
        Transcript.mapIdx_congr t hinterp_prev
      have hm_eq : interpTensorSponge r l' i m = interpTensorSponge r l₁ i m := by
        have hment : SpongeMentions (l₁ ++ [e₀]) i m := ⟨prev, next, c, by simp [e₀]⟩
        rw [hsplit, ← List.singleton_append, ← List.append_assoc]
        exact (hset.interp_append hno_merkle_from hment).trans (hset.chal l₁ prev m (next, c) i m)
      have hinterp_eq : interpTensorSponge r l' = interpTensorSponge r l := by
        funext j m'
        simp only [interpTensorSponge, hcom]
      have hsup' : SpongeSupports s₀ l' t prev := hsup₁.mono (by rw [hsplit]; simp)
      have hsup_l : SpongeSupports s₀ l t prev := hsup'.mono hperm.subset
      have huniq_l : ∀ t' : Transcript (SpongeStarkMsg F EF D_dig) (UTensorChal K fslots slots width) i,
          SpongeSupports s₀ l t' prev → t' = t := fun t' ht' =>
        spongeSupports_unique hsponge' (ht'.mono hperm.symm.subset) hsup'
      have he_l : (⟨.chal i prev m, (next, c)⟩ :
          Sigma (STAnsSponge F EF D_dig K fslots slots width)) ∈ l :=
        hperm.subset (by rw [hsplit]; simp)
      rw [← hmap, hinterp_eq] at hdoom₁
      rw [← hmap, ← hm_eq, hinterp_eq] at hnd₁
      exact hnoFlip ⟨i, prev, next, m, c, he_l, hi, t, hsup_l, huniq_l, hdoom₁, hnd₁⟩
  exact ⟨l', hperm, hlu, hcom, hnoFlips, hnoJoint⟩

end SpongeBridge

/-! ## Part 4: Concrete Forgery Event & Direct `hForge` Discharge (`forgePinned_implies_flip_or_collision`) -/

section ConcreteHForge

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ} {X W Y : Type} [Fintype X] [DecidableEq X]

/-- Transfer `OracleComp.Outcome` from any execution ending in `l_end` to any log `l'` containing
all lookups of `l_end`: every query hits `l'` immediately without mutating `l'`. -/
theorem outcome_of_dlookup_subset {Q : Type*} [DecidableEq Q] {A : Q → Type*} {α : Type*}
    {c : OracleComp A α} {l₀ l_end l' : Log A} {a : α}
    (hout : Outcome c l₀ a l_end)
    (hsub : ∀ q y, l_end.dlookup q = some y → l'.dlookup q = some y) :
    Outcome c l' a l' := by
  induction c generalizing l₀ with
  | pure v =>
    obtain ⟨rfl, _⟩ := outcome_pure.mp hout
    exact ⟨rfl, rfl⟩
  | queryBind q k ih =>
    cases h0 : l₀.dlookup q with
    | some y =>
      rw [outcome_queryBind_of_lookup h0] at hout
      have hq' : l'.dlookup q = some y := hsub q y (dlookup_of_prefix h0 hout.prefix)
      rw [outcome_queryBind_of_lookup hq']
      exact ih y hout
    | none =>
      rw [outcome_queryBind_of_fresh h0] at hout
      obtain ⟨y, hy⟩ := hout
      have hlu_step : (l₀ ++ ([⟨q, y⟩] : Log A)).dlookup q = some y := by
        rw [List.dlookup_append, h0, Option.none_or, List.dlookup_cons_eq]
      have hq' : l'.dlookup q = some y := hsub q y (dlookup_of_prefix hlu_step hy.prefix)
      rw [outcome_queryBind_of_lookup hq']
      exact ih y hy

/-- `BatchViolatesPinnedJ` depends on the log only through `spongeCommittedRow` (hence only
through `.other` hash lookups). -/
theorem batchViolatesPinnedJ_congr_committedRow
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ)
    {l₁ l₂ : Log (STAnsSponge F EF D_dig K fslots slots width)}
    (hcom : spongeCommittedRow l₁ = spongeCommittedRow l₂)
    (f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x) (a : PAttemptPruned F EF D_dig) :
    BatchViolatesPinnedJ s₀ M sys θ l₁ f a ↔ BatchViolatesPinnedJ s₀ M sys θ l₂ f a := by
  unfold BatchViolatesPinnedJ
  rw [hcom]

/-- **Concrete forgery event for CertiFRI's executable pinned batch STARK verifiers**
(`verifyBatchTensorPinned` when `multiArity = false`, `verifyBatchTensorMultiArityPinned`
when `multiArity = true`) on a compressed-oracle basis state `s = (advReg, D)`.

No abstract `Forge` predicate: `ForgePinned` directly states that the executable verifier
`batchPinnedPrunedSpongeAccepts` accepts `attempt s.1`, `BatchCoveredPinned` holds, the
verifier's queries (`shardsCompPinnedSponge`) are recorded in `bridge.dbLog s.2`, and the
Johnson-regime soundness witness fails (`BatchViolatesPinnedJ`). -/
def ForgePinned
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (attempt : X × W → PAttemptPruned F EF D_dig)
    (s : COState (X × W) X Y) : Prop :=
  let l := bridge.dbLog s.2
  ∃ f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) ∧
    batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f (attempt s.1) = true ∧
    BatchCoveredPinned sys B (attempt s.1) ∧
    (∃ l₀ b, Outcome (shardsCompPinnedSponge s₀ M sys B multiArity
      (batchFirstMessage sys (attempt s.1).batch.preamble)
      (pinnedMessage (attempt s.1).pinned) (attempt s.1).pinned
      ((attempt s.1).batch.proofs.toList.take B.shards) 0) l₀ b l) ∧
    BatchViolatesPinnedJ s₀ M sys θ l f (attempt s.1)

omit [DecidableEq X] in
/-- **Concrete `hForge` Discharge (`forgePinned_implies_flip_or_collision`).**
Directly invokes `Cryptix.CertiFRI.Exec.Stark.verifyBatchPinnedPrunedSpongeJ_good` (zero abstract
`hForge`, zero `sorry`) to prove that any compressed-oracle state `s` satisfying `ForgePinned`
must exhibit a database bad event (`DbHasSpongeBad`: digest collision / init-hit / cycle OR
incremental-sponge RBR state flip along `sdoomedPinnedL`). -/
theorem forgePinned_implies_flip_or_collision
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (attempt : X × W → PAttemptPruned F EF D_dig)
    (s : COState (X × W) X Y)
    (hforge : ForgePinned bridge s₀ M sys θ B multiArity attempt s) :
    DbHasSpongeBad bridge s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedPinnedL M sys (batchVariant sys B N) θ B (pinPcs multiArity M sys θ)))
      s.2 := by
  by_contra hno
  obtain ⟨f, hf, hacc, hcov, ⟨l₀, b, hout⟩, hviol⟩ := hforge
  obtain ⟨l', _, hlu, hcom, hgood⟩ := goodLogSponge_of_not_dbBad bridge
    (sdoomedPinnedL M sys (batchVariant sys B N) θ B (pinPcs multiArity M sys θ))
    s₀ (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) s.2 hno
  have hf' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
    hf x y (by rwa [← hlu x])
  have hout' : Outcome (shardsCompPinnedSponge s₀ M sys B multiArity
      (batchFirstMessage sys (attempt s.1).batch.preamble)
      (pinnedMessage (attempt s.1).pinned) (attempt s.1).pinned
      ((attempt s.1).batch.proofs.toList.take B.shards) 0) l' b l' :=
    outcome_of_dlookup_subset hout (fun q y hqy => by rwa [hlu q])
  have hviol' : BatchViolatesPinnedJ s₀ M sys θ l' f (attempt s.1) :=
    (batchViolatesPinnedJ_congr_committedRow s₀ M sys θ hcom f (attempt s.1)).mpr hviol
  exact verifyBatchPinnedPrunedSpongeJ_good s₀ M sys θ B multiArity hcap hplain h2 hfixed
    hheightOk hN hcast hmainW hθρ hθ1 hgood hf' (attempt s.1) hout' hacc hcov hviol'

end ConcreteHForge

/-! ## Part 5: Compressed-Oracle QROM Bound for `DbHasSpongeBad` -/

section SpongeQromBound

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ} {X W Y : Type}
  [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] [Fintype D_dig] [Nonempty D_dig]

/-- Helper: a `TransGen` path under `R'` either avoids `x` (giving `TransGen R`) or passes
through `x`. -/
private theorem transGen_avoid_or_hit {α : Type*} {R R' : α → α → Prop} (x : α)
    (hagree : ∀ u v, u ≠ x → v ≠ x → R' u v → R u v) :
    ∀ {a b : α}, Relation.TransGen R' a b →
      a ≠ x → b ≠ x →
      Relation.TransGen R a b ∨ (Relation.TransGen R' a x ∧ Relation.TransGen R' x b) := by
  intro a b htr
  induction htr with
  | single h =>
    intro ha hb
    exact Or.inl (Relation.TransGen.single (hagree _ _ ha hb h))
  | @tail b' c' hab hbc ih =>
    intro ha hc
    by_cases hb' : b' = x
    · subst hb'
      exact Or.inr ⟨hab, Relation.TransGen.single hbc⟩
    · rcases ih ha hb' with hR | ⟨hax, hxb⟩
      · exact Or.inl (hR.tail (hagree _ _ hb' hc hbc))
      · exact Or.inr ⟨hax, hxb.tail hbc⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  [Fintype Y] [Nonempty Y] [Fintype D_dig] [Nonempty D_dig] in
/-- Stability of `SpongeSupports` when adding `(x, some u)` whose output digest does not hit
any input digest in `D0` (or `s` itself). -/
private theorem spongeSupports_update_of_avoid
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (s₀ : D_dig) (r : ℕ) {D0 : X → Option Y} {x : X} (hx : D0 x = none) {u : Y}
    (havoid_dom : ∀ w, (D0 w).isSome → ∀ d ∈ bridge.inDigests r w, bridge.obs x u ≠ some d) :
    ∀ {i : ℕ} {t : Transcript (SpongeStarkMsg F EF D_dig) (UTensorChal K fslots slots width) i}
      {s : D_dig},
      bridge.obs x u ≠ some s →
      SpongeSupports s₀ (bridge.dbLog (Function.update D0 x (some u))) t s →
      SpongeSupports s₀ (bridge.dbLog D0) t s := by
  intro i t s hs hsup
  induction hsup with
  | nil => exact .nil
  | @snoc i t prev next m c hsup_prev hmem ih =>
    rw [bridge.mem_dbLog_iff] at hmem
    obtain ⟨w, yw, hDw, hdw⟩ := hmem
    have hne : w ≠ x := by
      rintro rfl
      rw [Function.update_self, Option.some.injEq] at hDw
      subst hDw
      exact hs (bridge.decodeEntry_obs hdw)
    rw [Function.update_of_ne hne] at hDw
    have hprev_in : prev ∈ bridge.inDigests r w := by
      rw [bridge.decodeEntry_inDigests r hdw]
      simp [spongeEntryIn]
    have hprev_avoid : bridge.obs x u ≠ some prev :=
      havoid_dom w (by simp [hDw]) prev hprev_in
    exact .snoc (ih hprev_avoid) ((bridge.mem_dbLog_iff D0 _).mpr ⟨w, yw, hDw, hdw⟩)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D_dig]
  [Fintype Y] [Nonempty Y] [Fintype D_dig] [Nonempty D_dig] in
/-- Stability of `SpongeOpens` and `spongeCommittedRow` at any digest `root` referenced as an
input digest of `D0`, when `(x, some u)` does not output any input digest of `D0`. -/
private theorem spongeCommittedRow_update_eq_of_avoid
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (r : ℕ) {D0 : X → Option Y} {x : X} (hx : D0 x = none) {u : Y}
    (havoid_dom : ∀ w, (D0 w).isSome → ∀ d ∈ bridge.inDigests r w, bridge.obs x u ≠ some d)
    {root : D_dig} (hroot : ∃ w, (D0 w).isSome ∧ root ∈ bridge.inDigests r w) :
    spongeCommittedRow (bridge.dbLog (Function.update D0 x (some u))) root =
      spongeCommittedRow (bridge.dbLog D0) root := by
  set D1 := Function.update D0 x (some u)
  let P : D_dig → Prop := fun d => ∃ w, (D0 w).isSome ∧ d ∈ bridge.inDigests r w
  have hnd0 : ((bridge.dbLog D0).map Sigma.fst).Nodup := bridge.nodup_map_fst_dbLog D0
  have hnd1 : ((bridge.dbLog D1).map Sigma.fst).Nodup := bridge.nodup_map_fst_dbLog D1
  have hA : ∀ q y, P y → spongeHashLookup (bridge.dbLog D1) q = some y →
      spongeHashLookup (bridge.dbLog D0) q = some y := by
    intro q y ⟨w, hw, hdw⟩ hq1
    have hq1' : (⟨.other q, y⟩ : Sigma (STAnsSponge F EF D_dig K fslots slots width)) ∈
        bridge.dbLog D1 :=
      (dlookup_eq_some_iff_of_nodup_fst hnd1 (q := .other q) (a := y)).mp hq1
    rw [bridge.mem_dbLog_iff] at hq1'
    obtain ⟨w', y', hDw', hdw'⟩ := hq1'
    have hne : w' ≠ x := by
      rintro rfl
      dsimp only [D1] at hDw'
      rw [Function.update_self, Option.some.injEq] at hDw'
      subst hDw'
      exact havoid_dom w hw y hdw (bridge.decodeEntry_obs hdw')
    dsimp only [D1] at hDw'
    rw [Function.update_of_ne hne] at hDw'
    exact (dlookup_eq_some_iff_of_nodup_fst hnd0 (q := .other q) (a := y)).mpr
      ((bridge.mem_dbLog_iff D0 _).mpr ⟨w', y', hDw', hdw'⟩)
  have hB : ∀ a b y, P y → spongeHashLookup (bridge.dbLog D1) (.node a b) = some y →
      P a ∧ P b := by
    intro a b y hy hq1
    have hq0 := hA (.node a b) y hy hq1
    have hq0' : (⟨.other (.node a b), y⟩ : Sigma (STAnsSponge F EF D_dig K fslots slots width)) ∈
        bridge.dbLog D0 :=
      (dlookup_eq_some_iff_of_nodup_fst hnd0 (q := .other (.node a b)) (a := y)).mp hq0
    rw [bridge.mem_dbLog_iff] at hq0'
    obtain ⟨w, yw, hDw, hdw⟩ := hq0'
    have hin := bridge.decodeEntry_inDigests r hdw
    simp only [spongeEntryIn] at hin
    exact ⟨⟨w, by simp [hDw], by rw [hin]; simp⟩, ⟨w, by simp [hDw], by rw [hin]; simp⟩⟩
  have hopens : ∀ dims index rows,
      SpongeOpens (bridge.dbLog D1) root dims index rows ↔
        SpongeOpens (bridge.dbLog D0) root dims index rows := by
    intro dims index rows
    constructor
    · exact SpongeOpens.transfer hA hB hroot
    · intro h0
      refine h0.transfer (P := fun _ => True) (fun q y _ hq0 => ?_)
        (fun _ _ _ _ _ => ⟨trivial, trivial⟩) trivial
      have hq0' : (⟨.other q, y⟩ : Sigma (STAnsSponge F EF D_dig K fslots slots width)) ∈
          bridge.dbLog D0 :=
        (dlookup_eq_some_iff_of_nodup_fst hnd0 (q := .other q) (a := y)).mp hq0
      exact (dlookup_eq_some_iff_of_nodup_fst hnd1 (q := .other q) (a := y)).mpr
        (bridge.dbLog_subset_update hx u hq0')
  have hopens_eq : SpongeOpens (bridge.dbLog D1) root = SpongeOpens (bridge.dbLog D0) root :=
    funext fun dims => funext fun index => funext fun rows => propext (hopens dims index rows)
  funext dims m i
  unfold spongeCommittedRow SpongeShowsRow
  rw [hopens_eq]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D_dig]
  [Fintype Y] [Nonempty Y] [Fintype D_dig] [Nonempty D_dig] in
/-- Stability of `interpTensorSponge` on messages mentioned by a `D0`-supported entry when
`(x, some u)` avoids all input digests of `D0`. -/
private theorem interpTensorSponge_update_eq_of_mentions
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (r : ℕ) {D0 : X → Option Y} {x : X} (hx : D0 x = none) {u : Y}
    (havoid_dom : ∀ w, (D0 w).isSome → ∀ d ∈ bridge.inDigests r w, bridge.obs x u ≠ some d)
    {j : ℕ} {m : SpongeStarkMsg F EF D_dig}
    (hment : SpongeMentions (bridge.dbLog D0) j m) :
    interpTensorSponge r (bridge.dbLog (Function.update D0 x (some u))) j m =
      interpTensorSponge r (bridge.dbLog D0) j m := by
  obtain ⟨prev, next, c, hmem⟩ := hment
  obtain ⟨w, yw, hDw, hdw⟩ := (bridge.mem_dbLog_iff D0 _).mp hmem
  by_cases hj : j < r
  · simp only [interpTensorSponge, hj, ↓reduceIte, readSpongeStep]
    have him :
        (m.chunk, fun root =>
          if root ∈ (digestsIn m.chunk).take 1
          then spongeCommittedRow (bridge.dbLog (Function.update D0 x (some u))) root
          else fun _ _ _ => none) =
        (m.chunk, fun root =>
          if root ∈ (digestsIn m.chunk).take 1
          then spongeCommittedRow (bridge.dbLog D0) root
          else fun _ _ _ => none) := by
      refine congrArg (Prod.mk m.chunk) (funext fun root => ?_)
      by_cases hrt : root ∈ (digestsIn m.chunk).take 1
      · simp only [hrt, ↓reduceIte]
        refine spongeCommittedRow_update_eq_of_avoid bridge r hx havoid_dom ⟨w, by simp [hDw], ?_⟩
        rw [bridge.decodeEntry_inDigests r hdw]
        simp only [spongeEntryIn, hj, ↓reduceIte]
        exact List.mem_cons_of_mem prev hrt
      · simp [hrt]
    cases m <;> exact congrArg _ him
  · simp [interpTensorSponge, hj]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D_dig]
  [Fintype Y] [Nonempty Y] [Fintype D_dig] [Nonempty D_dig] in
/-- Stability of `SpongeCommittedRow` when adding a `.chal` query `x` (hash lookups are unchanged). -/
private theorem interpTensorSponge_update_chal
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (r : ℕ) {D0 : X → Option Y} {x : X} (hx : D0 x = none) {u : Y}
    {i : ℕ} {prev : D_dig} {m : SpongeStarkMsg F EF D_dig}
    (hdec : bridge.decQuery x = some (.chal i prev m)) :
    interpTensorSponge r (bridge.dbLog (Function.update D0 x (some u))) =
      interpTensorSponge r (bridge.dbLog D0) := by
  set D1 := Function.update D0 x (some u)
  have hnd0 : ((bridge.dbLog D0).map Sigma.fst).Nodup := bridge.nodup_map_fst_dbLog D0
  have hnd1 : ((bridge.dbLog D1).map Sigma.fst).Nodup := bridge.nodup_map_fst_dbLog D1
  have hlu : ∀ hq : HashQuery K D_dig,
      (bridge.dbLog D1).dlookup (.other hq) = (bridge.dbLog D0).dlookup (.other hq) := by
    intro hq
    cases h1 : (bridge.dbLog D1).dlookup (.other hq) with
    | some d =>
      symm
      rw [dlookup_eq_some_iff_of_nodup_fst hnd1, bridge.mem_dbLog_iff] at h1
      obtain ⟨w, yw, hDw, hdw⟩ := h1
      have hne : w ≠ x := by
        rintro rfl
        have := bridge.decodeEntry_fst hdw
        rw [hdec] at this
        cases this
      dsimp only [D1] at hDw
      rw [Function.update_of_ne hne] at hDw
      exact (dlookup_eq_some_iff_of_nodup_fst hnd0).mpr
        ((bridge.mem_dbLog_iff D0 _).mpr ⟨w, yw, hDw, hdw⟩)
    | none =>
      cases h0 : (bridge.dbLog D0).dlookup (.other hq) with
      | none => rfl
      | some d =>
        have hmem1 := bridge.dbLog_subset_update hx u
          ((dlookup_eq_some_iff_of_nodup_fst hnd0).mp h0)
        have := (dlookup_eq_some_iff_of_nodup_fst hnd1).mpr hmem1
        rw [h1] at this; cases this
  have hcom := spongeCommittedRow_congr_dlookup hlu
  funext j m'
  simp only [interpTensorSponge, hcom]

omit [Nonempty Y] [Nonempty D_dig] in
/-- **Entering `DbHasSpongeBad` fraction bound**: on a database `D0` of size `≤ k` with
`D0 x = none` and `¬ DbHasSpongeBad D0`, at most a fraction `ε_rbr + 3 * (k + 1) / |D_dig|`
of answers `u : Y` cause `DbHasSpongeBad (Function.update D0 x (some u))`. -/
theorem fractionLE_enter_spongeBad [Fintype K]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    {s₀ : D_dig} {r : ℕ}
    {doomed : ∀ i, Transcript (SpongeStarkIMsg F EF D_dig K) (UTensorChal K fslots slots width) i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    {k : ℕ} {D0 : X → Option Y} {x : X}
    (hsz : dbSize D0 ≤ k) (hx : D0 x = none)
    (hno : ¬ DbHasSpongeBad bridge s₀ r doomed D0) :
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun u : Y => DbHasSpongeBad bridge s₀ r doomed (Function.update D0 x (some u)))
      (ε_rbr + 3 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) := by
  let DomList : List X := (Finset.univ.filter fun w : X => (D0 w).isSome).toList
  have hDomLen : DomList.length = dbSize D0 := Finset.length_toList _
  have hmemDom : ∀ w, w ∈ DomList ↔ (D0 w).isSome := fun w => by
    simp [DomList]
  let OutList : List D_dig := DomList.filterMap fun w => (D0 w).bind (bridge.obs w)
  let InList : List D_dig := DomList.flatMap (bridge.inDigests r)
  let BadDigs : List D_dig := s₀ :: (OutList ++ bridge.inDigests r x ++ InList)
  have hOutLen : OutList.length ≤ dbSize D0 :=
    (List.length_filterMap_le _ _).trans hDomLen.le
  have hInLen : InList.length ≤ 2 * dbSize D0 := by
    have hflat : ∀ (xs : List X), (xs.flatMap (bridge.inDigests r)).length ≤ 2 * xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have ha := bridge.length_inDigests_le r a
        omega
    exact (hflat DomList).trans (by rw [hDomLen])
  have hBadLen : BadDigs.length ≤ 3 * (k + 1) := by
    have hxlen := bridge.length_inDigests_le r x
    simp only [BadDigs, List.length_cons, List.length_append]
    omega
  have hFracDig : Cryptix.CertiFRI.Oracle.FractionLE
      (fun u : Y => ∃ z ∈ BadDigs, bridge.obs x u = some z)
      (3 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) := by
    have hlist := Cryptix.CertiFRI.Oracle.FractionLE.exists_mem_list BadDigs
      (fun z _ => hObs x z)
    refine hlist.mono_right ?_
    rw [mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast hBadLen
  -- RBR flip predicate at query `x` against fixed database `D0`.
  let FlipAtD0 : Y → Prop := fun u =>
    match bridge.decQuery x with
    | some (.chal i prev m) =>
      i < r ∧ ∃ t : Transcript (SpongeStarkMsg F EF D_dig) (UTensorChal K fslots slots width) i,
        SpongeSupports s₀ (bridge.dbLog D0) t prev ∧
        (∀ t' : Transcript (SpongeStarkMsg F EF D_dig) (UTensorChal K fslots slots width) i,
          SpongeSupports s₀ (bridge.dbLog D0) t' prev → t' = t) ∧
        doomed i (t.mapIdx (interpTensorSponge r (bridge.dbLog D0))) ∧
        ¬ doomed (i + 1) ((t.mapIdx (interpTensorSponge r (bridge.dbLog D0))).snoc
          (interpTensorSponge r (bridge.dbLog D0) i m) (bridge.extractChal u))
    | _ => False
  have hFracFlip : Cryptix.CertiFRI.Oracle.FractionLE FlipAtD0 ε_rbr := by
    unfold FlipAtD0
    cases hdec : bridge.decQuery x with
    | none => exact Cryptix.CertiFRI.Oracle.FractionLE.false.mono_right hε0
    | some q =>
      cases q with
      | other _ => exact Cryptix.CertiFRI.Oracle.FractionLE.false.mono_right hε0
      | chal i prev m =>
        by_cases hcond : i < r ∧
            ∃ t : Transcript (SpongeStarkMsg F EF D_dig) (UTensorChal K fslots slots width) i,
              SpongeSupports s₀ (bridge.dbLog D0) t prev ∧
              (∀ t' : Transcript (SpongeStarkMsg F EF D_dig) (UTensorChal K fslots slots width) i,
                SpongeSupports s₀ (bridge.dbLog D0) t' prev → t' = t) ∧
              doomed i (t.mapIdx (interpTensorSponge r (bridge.dbLog D0)))
        · obtain ⟨hi, t, _, huniq, hdoom⟩ := hcond
          have hrbr := (hsound i hi (t.mapIdx (interpTensorSponge r (bridge.dbLog D0)))
            (interpTensorSponge r (bridge.dbLog D0) i m) hdoom).mono_right (hε i hi)
          refine (hExtract _ _ hrbr).mono_left fun u hu => ?_
          obtain ⟨_, t', hsup', _, _, hnd'⟩ := hu
          have hteq : t' = t := huniq t' hsup'
          subst hteq
          exact hnd'
        · refine (Cryptix.CertiFRI.Oracle.FractionLE.false.mono_right hε0).mono_left fun u hu => ?_
          obtain ⟨hi, t, hsup, huniq, hdoom, _⟩ := hu
          exact hcond ⟨hi, t, hsup, huniq, hdoom⟩
  -- Show every `u` triggering `DbHasSpongeBad (update D0 x (some u))` satisfies `FlipAtD0 u ∨ ∃ z ∈ BadDigs, obs x u = some z`.
  refine (hFracFlip.or hFracDig).mono_left fun u hbad => ?_
  by_cases hhit : ∃ z ∈ BadDigs, bridge.obs x u = some z
  · exact Or.inr hhit
  · left
    set D1 := Function.update D0 x (some u)
    have havoid : ∀ z ∈ BadDigs, bridge.obs x u ≠ some z := fun z hz heq => hhit ⟨z, hz, heq⟩
    have havoid_s0 : bridge.obs x u ≠ some s₀ := havoid s₀ (by simp [BadDigs])
    have havoid_out : ∀ w yw z, D0 w = some yw → bridge.obs w yw = some z → bridge.obs x u ≠ some z := by
      intro w yw z hDw hobs
      refine havoid z ?_
      simp only [BadDigs, List.mem_cons, List.mem_append, OutList, List.mem_filterMap]
      right; left; left
      exact ⟨w, (hmemDom w).mpr (by simp [hDw]), by simp [hDw, hobs]⟩
    have havoid_x : ∀ d ∈ bridge.inDigests r x, bridge.obs x u ≠ some d := fun d hd =>
      havoid d (by simp [BadDigs, hd])
    have havoid_dom : ∀ w, (D0 w).isSome → ∀ d ∈ bridge.inDigests r w, bridge.obs x u ≠ some d := by
      intro w hw d hd
      refine havoid d ?_
      simp only [BadDigs, List.mem_cons, List.mem_append, InList, List.mem_flatMap]
      right; right
      exact ⟨w, (hmemDom w).mpr hw, hd⟩
    -- 1. `¬ DbHasCollision bridge.obs D1`.
    have hnoCol1 : ¬ DbHasCollision bridge.obs D1 := by
      rintro ⟨x₁, x₂, hne, y₁, y₂, z, h1, h2, ho1, ho2⟩
      dsimp only [D1] at h1 h2
      by_cases hx1 : x₁ = x
      · subst hx1
        rw [Function.update_self, Option.some.injEq] at h1; subst h1
        rw [Function.update_of_ne hne.symm] at h2
        exact havoid_out x₂ y₂ z h2 ho2 ho1
      · by_cases hx2 : x₂ = x
        · subst hx2
          rw [Function.update_of_ne hx1] at h1
          rw [Function.update_self, Option.some.injEq] at h2; subst h2
          exact havoid_out x₁ y₁ z h1 ho1 ho2
        · rw [Function.update_of_ne hx1] at h1
          rw [Function.update_of_ne hx2] at h2
          exact hno (.inl (.inl ⟨x₁, x₂, hne, y₁, y₂, z, h1, h2, ho1, ho2⟩))
    -- 2. `¬ DbHasInitHit s₀ bridge.obs D1`.
    have hnoInit1 : ¬ DbHasInitHit s₀ bridge.obs D1 := by
      rintro ⟨x', y', hDx', ho⟩
      dsimp only [D1] at hDx'
      by_cases hx' : x' = x
      · subst hx'
        rw [Function.update_self, Option.some.injEq] at hDx'; subst hDx'
        exact havoid_s0 ho
      · rw [Function.update_of_ne hx'] at hDx'
        exact hno (.inl (.inr (.inl ⟨x', y', hDx', ho⟩)))
    -- 3. `¬ DbHasCycle (bridge.inDigests r) bridge.obs D1`.
    have hnoCyc1 : ¬ DbHasCycle (bridge.inDigests r) bridge.obs D1 := by
      have hno_step_x : ∀ x', ¬ DbDep (bridge.inDigests r) bridge.obs D1 x x' := by
        rintro x' ⟨hx'some, y₁, z, hD1x, ho, hz⟩
        dsimp only [D1] at hx'some hD1x
        rw [Function.update_self, Option.some.injEq] at hD1x; subst hD1x
        by_cases heq : x' = x
        · subst heq; exact havoid_x z hz ho
        · rw [Function.update_of_ne heq] at hx'some
          exact havoid_dom x' hx'some z hz ho
      have hno_cyc_x : ¬ Relation.TransGen (DbDep (bridge.inDigests r) bridge.obs D1) x x := by
        have hno_from_x : ∀ b, ¬ Relation.TransGen (DbDep (bridge.inDigests r) bridge.obs D1) x b := by
          intro b htb
          induction htb with
          | single h => exact hno_step_x _ h
          | tail _ _ ih => exact ih
        exact hno_from_x x
      rintro ⟨a, hta⟩
      by_cases ha : a = x
      · subst ha; exact hno_cyc_x hta
      · have hagree : ∀ u' v', u' ≠ x → v' ≠ x →
            DbDep (bridge.inDigests r) bridge.obs D1 u' v' →
            DbDep (bridge.inDigests r) bridge.obs D0 u' v' := by
          intro u' v' hu' hv' ⟨hvs, y₁, z, hus, ho, hz⟩
          dsimp only [D1] at hvs hus
          rw [Function.update_of_ne hv'] at hvs
          rw [Function.update_of_ne hu'] at hus
          exact ⟨hvs, y₁, z, hus, ho, hz⟩
        rcases transGen_avoid_or_hit x hagree hta ha ha with h0 | ⟨hax, hxa⟩
        · exact hno (.inl (.inr (.inr ⟨a, h0⟩)))
        · exact hno_cyc_x (hxa.trans hax)
    -- 4. Hence `DbHasSpongeFlip bridge s₀ r doomed D1` holds.
    have hfl1 : DbHasSpongeFlip bridge s₀ r doomed D1 := by
      rcases hbad with (hcol | hinit | hcyc) | hfl
      · exact absurd hcol hnoCol1
      · exact absurd hinit hnoInit1
      · exact absurd hcyc hnoCyc1
      · exact hfl
    obtain ⟨i, prev, next, m, c, hmem, hi, t, hsup1, huniq1, hd1, hnd1⟩ := hfl1
    obtain ⟨x', y', hDx', hdx'⟩ := (bridge.mem_dbLog_iff D1 _).mp hmem
    dsimp only [D1] at hDx'
    by_cases hxx' : x' = x
    · -- Witness is `x` itself => `FlipAtD0 u`!
      subst x'
      rw [Function.update_self, Option.some.injEq] at hDx'; subst y'
      have hdecx : bridge.decQuery x = some (.chal i prev m) := bridge.decodeEntry_fst hdx'
      have hc_eq : bridge.extractChal u = c := by
        unfold SpongeDbBridge.decodeEntry at hdx'
        cases hobs : bridge.obs x u with
        | none => simp [hdecx, hobs] at hdx'
        | some d =>
          simp only [hdecx, hobs, Option.some.injEq] at hdx'
          exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hdx').2)).2
      have hprev_in : prev ∈ bridge.inDigests r x := by
        rw [bridge.decodeEntry_inDigests r hdx']; simp [spongeEntryIn]
      have hsup0 : SpongeSupports s₀ (bridge.dbLog D0) t prev :=
        spongeSupports_update_of_avoid bridge s₀ r hx havoid_dom (havoid_x prev hprev_in) hsup1
      have huniq0 : ∀ t' : Transcript (SpongeStarkMsg F EF D_dig) (UTensorChal K fslots slots width) i,
          SpongeSupports s₀ (bridge.dbLog D0) t' prev → t' = t := fun t' ht' =>
        huniq1 t' (ht'.mono (bridge.dbLog_subset_update hx u))
      have hinterp := interpTensorSponge_update_chal bridge r hx (u := u) hdecx
      rw [hinterp] at hd1 hnd1
      unfold FlipAtD0
      rw [hdecx, hc_eq]
      exact ⟨hi, t, hsup0, huniq0, hd1, hnd1⟩
    · -- Witness `x' ≠ x` was already in `D0`, contradicting `¬ DbHasSpongeBad D0`!
      exfalso
      rw [Function.update_of_ne hxx'] at hDx'
      have hmem0 : (⟨.chal i prev m, (next, c)⟩ :
          Sigma (STAnsSponge F EF D_dig K fslots slots width)) ∈ bridge.dbLog D0 :=
        (bridge.mem_dbLog_iff D0 _).mpr ⟨x', y', hDx', hdx'⟩
      have hprev_in : prev ∈ bridge.inDigests r x' := by
        rw [bridge.decodeEntry_inDigests r hdx']; simp [spongeEntryIn]
      have hsup0 : SpongeSupports s₀ (bridge.dbLog D0) t prev :=
        spongeSupports_update_of_avoid bridge s₀ r hx havoid_dom
          (havoid_dom x' (by simp [hDx']) prev hprev_in) hsup1
      have huniq0 : ∀ t' : Transcript (SpongeStarkMsg F EF D_dig) (UTensorChal K fslots slots width) i,
          SpongeSupports s₀ (bridge.dbLog D0) t' prev → t' = t := fun t' ht' =>
        huniq1 t' (ht'.mono (bridge.dbLog_subset_update hx u))
      have hmap : t.mapIdx (interpTensorSponge r (bridge.dbLog D1)) =
          t.mapIdx (interpTensorSponge r (bridge.dbLog D0)) :=
        Transcript.mapIdx_congr t fun j m' hj =>
          interpTensorSponge_update_eq_of_mentions bridge r hx havoid_dom (hsup0.mentions j m' hj)
      have hm_eq : interpTensorSponge r (bridge.dbLog D1) i m =
          interpTensorSponge r (bridge.dbLog D0) i m :=
        interpTensorSponge_update_eq_of_mentions bridge r hx havoid_dom ⟨prev, next, c, hmem0⟩
      rw [hmap] at hd1 hnd1
      rw [hm_eq] at hnd1
      exact hno (.inr ⟨i, prev, next, m, c, hmem0, hi, t, hsup0, huniq0, hd1, hnd1⟩)

omit [Nonempty Y] [Nonempty D_dig] in
/-- **Leaving `DbHasSpongeBad` fraction bound**: on a database `D0` of size `≤ k` with
`D0 x = none` and `DbHasSpongeBad D0`, at most a fraction `2 * (k + 1) / |D_dig|` of
answers `u : Y` make `¬ DbHasSpongeBad (Function.update D0 x (some u))`. -/
theorem fractionLE_leave_spongeBad
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    {s₀ : D_dig} {r : ℕ}
    {doomed : ∀ i, Transcript (SpongeStarkIMsg F EF D_dig K) (UTensorChal K fslots slots width) i → Prop}
    {k : ℕ} {D0 : X → Option Y} {x : X}
    (hsz : dbSize D0 ≤ k) (hx : D0 x = none)
    (hbad0 : DbHasSpongeBad bridge s₀ r doomed D0) :
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun u : Y => ¬ DbHasSpongeBad bridge s₀ r doomed (Function.update D0 x (some u)))
      (2 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) := by
  let DomList : List X := (Finset.univ.filter fun w : X => (D0 w).isSome).toList
  have hDomLen : DomList.length = dbSize D0 := Finset.length_toList _
  have hmemDom : ∀ w, w ∈ DomList ↔ (D0 w).isSome := fun w => by simp [DomList]
  let InList : List D_dig := DomList.flatMap (bridge.inDigests r)
  have hInLen : InList.length ≤ 2 * (k + 1) := by
    have hflat : ∀ (xs : List X), (xs.flatMap (bridge.inDigests r)).length ≤ 2 * xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have ha := bridge.length_inDigests_le r a
        omega
    exact (hflat DomList).trans (by rw [hDomLen]; omega)
  have hFracIn : Cryptix.CertiFRI.Oracle.FractionLE
      (fun u : Y => ∃ z ∈ InList, bridge.obs x u = some z)
      (2 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) := by
    have hlist := Cryptix.CertiFRI.Oracle.FractionLE.exists_mem_list InList (fun z _ => hObs x z)
    refine hlist.mono_right ?_
    rw [mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast hInLen
  refine hFracIn.mono_left fun u hnbad1 => ?_
  by_contra hnohit
  have havoid_dom : ∀ w, (D0 w).isSome → ∀ d ∈ bridge.inDigests r w, bridge.obs x u ≠ some d := by
    intro w hw d hd heq
    exact hnohit ⟨d, List.mem_flatMap.mpr ⟨w, (hmemDom w).mpr hw, hd⟩, heq⟩
  rcases hbad0 with hdig0 | hfl0
  · exact hnbad1 (.inl (dbHasDigestBad_mono s₀ (bridge.inDigests r) bridge.obs hx u hdig0))
  · obtain ⟨i, prev, next, m, c, hmem0, hi, t, hsup0, huniq0, hd0, hnd0⟩ := hfl0
    set D1 := Function.update D0 x (some u)
    obtain ⟨w, yw, hDw, hdw⟩ := (bridge.mem_dbLog_iff D0 _).mp hmem0
    have hprev_in : prev ∈ bridge.inDigests r w := by
      rw [bridge.decodeEntry_inDigests r hdw]; simp [spongeEntryIn]
    have hmem1 : (⟨.chal i prev m, (next, c)⟩ :
        Sigma (STAnsSponge F EF D_dig K fslots slots width)) ∈ bridge.dbLog D1 :=
      bridge.dbLog_subset_update hx u hmem0
    have hsup1 : SpongeSupports s₀ (bridge.dbLog D1) t prev :=
      hsup0.mono (bridge.dbLog_subset_update hx u)
    have huniq1 : ∀ t' : Transcript (SpongeStarkMsg F EF D_dig) (UTensorChal K fslots slots width) i,
        SpongeSupports s₀ (bridge.dbLog D1) t' prev → t' = t := fun t' ht' =>
      huniq0 t' (spongeSupports_update_of_avoid bridge s₀ r hx havoid_dom
        (havoid_dom w (by simp [hDw]) prev hprev_in) ht')
    have hmap : t.mapIdx (interpTensorSponge r (bridge.dbLog D1)) =
        t.mapIdx (interpTensorSponge r (bridge.dbLog D0)) :=
      Transcript.mapIdx_congr t fun j m' hj =>
        interpTensorSponge_update_eq_of_mentions bridge r hx havoid_dom (hsup0.mentions j m' hj)
    have hm_eq : interpTensorSponge r (bridge.dbLog D1) i m =
        interpTensorSponge r (bridge.dbLog D0) i m :=
      interpTensorSponge_update_eq_of_mentions bridge r hx havoid_dom ⟨prev, next, c, hmem0⟩
    rw [← hmap] at hd0 hnd0
    rw [← hm_eq] at hnd0
    exact hnbad1 (.inr ⟨i, prev, next, m, c, hmem1, hi, t, hsup1, huniq1, hd0, hnd0⟩)

/-- **Unconditional QROM Compressed-Oracle Bound for Incremental-Sponge Bad Events.**
For ANY `RbrSound` sponge predicate `doomed` (with per-round error `≤ ε_rbr`) and any
`N`-query quantum algorithm interacting with `compressedOracle V`,
```
measProb (DbHasSpongeBad bridge s₀ r doomed) (runAlg alg N)
  ≤ 32 * N ^ 2 * ε_rbr + 96 * N ^ 3 / |D_dig|.
```
Zero custom axioms and zero `sorry`s. -/
theorem compressed_oracle_sponge_bad_bound [Fintype K]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    {s₀ : D_dig} {r : ℕ}
    {doomed : ∀ i, Transcript (SpongeStarkIMsg F EF D_dig K) (UTensorChal K fslots slots width) i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    [DecidablePred (DbHasSpongeBad bridge s₀ r doomed)]
    (N : ℕ) :
    measProb (fun s => DbHasSpongeBad bridge s₀ r doomed s.2) (runAlg alg N) ≤
      32 * (N : ℝ) ^ 2 * ε_rbr +
      96 * (N : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) := by
  have hcomb := compressed_oracle_combined_bound (D_dig := D_dig) hV alg hO
    (DbHasSpongeBad bridge s₀ r doomed)
    (not_dbHasSpongeBad_emptyDB bridge s₀ r doomed)
    (C1h := 16) (C2h := 48) (ε_rbr := ε_rbr) (by norm_num) (by norm_num) hε0
    (fun k => ε_rbr + 3 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))
    (fun k => 2 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ))
    (fun k => by positivity) (fun k => by positivity)
    (fun k _ _ hsz hx hno => fractionLE_enter_spongeBad bridge hObs hExtract hsound hε hε0 hsz hx hno)
    (fun k _ _ hsz hx hbad => fractionLE_leave_spongeBad bridge hObs hsz hx hbad)
    (fun k => by ring_nf; linarith)
    (fun k => by
      have hterm1 : 0 ≤ 16 * ε_rbr := by positivity
      have hterm2 : 0 ≤ ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) := by positivity
      have h40 : 20 * (2 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) =
          40 * (((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) := by ring
      have h48 : 48 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) =
          48 * (((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) := by ring
      linarith)
    N
  simpa [show (2 : ℝ) * 16 = 32 by norm_num, show (2 : ℝ) * 48 = 96 by norm_num] using hcomb

end SpongeQromBound

/-! ## Part 6: End-to-End Concrete QROM Soundness for Pinned STARK Verifiers -/

section EndToEndPinnedQrom

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Fintype K] [Inhabited D_dig] [DecidableEq D_dig]
  [Fintype D_dig] [Nonempty D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ} {X W Y : Type}
  [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]

/-- **Unconditional `QromBcsLiftingModel D_dig` for CertiFRI's Executable Pinned Batch Verifier**
(`verifyBatchTensorPinned` when `multiArity = false`, `verifyBatchTensorMultiArityPinned`
when `multiArity = true`), with explicit compressed-oracle constants `C1 = 32, C2 = 96`
(`≤ cms19Conservative = ⟨32, 128⟩`), zero abstract `Forge`, zero undischarged `hForge`,
zero custom axioms, and zero `sorry`s. -/
noncomputable def qrom_bcs_model_verifyBatchPinned
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    (Q Nv : ℕ)
    (attempt : X × W → PAttemptPruned F EF D_dig)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    QromBcsLiftingModel D_dig where
  C1 := 32
  C2 := 96
  hC1 := by norm_num
  hC2 := by norm_num
  Q := Q
  Nv := Nv
  ε_rbr := εmax
  hε_nonneg := h0
  forgeProb := measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv))
  hforge_nonneg := measProb_nonneg _ _
  hbound := by
    let _ : DecidablePred (DbHasSpongeBad bridge s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedPinnedL M sys (batchVariant sys B N) θ B
        (pinPcs multiArity M sys θ)))) := Classical.decPred _
    have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
      hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
    have hrbr : RbrSound (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
        (collapseDoomed (sdoomedPinnedL M sys (batchVariant sys B N) θ B
          (pinPcs multiArity M sys θ)))
        (fun _ => εmax) :=
      rbrSound_collapseDoomed h0
        (fun msgs _ hlen hd m =>
          (fractionLE_sdoomedPinnedL hεpcs hθ0 hθ1 hgap hL hfslots
            (pinPcsStep hεpcs hfslots hslots hwidth hcommit hquery hpcs) hlen m hd).mono_right
            (hε msgs.length))
        (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
    have himp : ∀ s, ForgePinned bridge s₀ M sys θ B multiArity attempt s →
        DbHasSpongeBad bridge s₀
          (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
          (collapseDoomed (sdoomedPinnedL M sys (batchVariant sys B N) θ B
            (pinPcs multiArity M sys θ))) s.2 :=
      fun s hs => forgePinned_implies_flip_or_collision bridge s₀ M sys θ B multiArity
        hpcs.hcap hplain h2 hfixed hheightOk hN hcast hmainW hθρ hθ1 attempt s hs
    have hmono := measProb_mono himp (runAlg alg (Q + Nv))
    have hbad := compressed_oracle_sponge_bad_bound bridge hObs hExtract (s₀ := s₀) hrbr
      (fun _ _ => le_rfl) h0 hV alg hO (Q + Nv)
    have hNcast : ((Q + Nv : ℕ) : ℝ) = (Q + Nv : ℝ) := Nat.cast_add Q Nv
    rw [hNcast] at hbad
    exact hmono.trans hbad

/-- **End-to-End Concrete QROM Soundness for `verifyBatchTensorPinned` &
`verifyBatchTensorMultiArityPinned` (`qrom_soundness_verifyBatchPinned`).**
Directly bounds the Born-rule measurement probability of the concrete forgery event
`ForgePinned` (accepted by `batchPinnedPrunedSpongeAccepts`, covered by `BatchCoveredPinned`,
verifier queries recorded in the database, and violating `BatchViolatesPinnedJ`) after
`Q + Nv` compressed-oracle queries:
```
measProb (ForgePinned ...) (runAlg alg (Q + Nv))
  ≤ 32 * (Q + Nv) ^ 2 * εmax + 96 * (Q + Nv) ^ 3 / |D_dig|.
``` -/
theorem qrom_soundness_verifyBatchPinned
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    (Q Nv : ℕ)
    (attempt : X × W → PAttemptPruned F EF D_dig)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv)) ≤
      32 * (Q + Nv : ℝ) ^ 2 * εmax +
      96 * (Q + Nv : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) :=
  (qrom_bcs_model_verifyBatchPinned bridge hObs hExtract s₀ M sys θ B multiArity hplain h2 hmainW
    hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
    hV alg hO Q Nv attempt).hbound

/-- **End-to-End 64-bit QROM Soundness over 32-byte `Cryptix.CertiFRI.P3.Digest` (`|Digest| = 2 ^ 256`)**
for both `verifyBatchTensorPinned` (`multiArity = false`) and
`verifyBatchTensorMultiArityPinned` (`multiArity = true`): at `εmax ≤ (3 / 4) / 2 ^ 133` and
`Q + Nv ≤ 2 ^ 64`, `measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 64) ^ 2`. -/
theorem qrom64_verifyBatchPinned_digest32
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  let m := qrom_bcs_model_verifyBatchPinned bridge hObs hExtract s₀ M sys θ B multiArity hplain h2
    hmainW hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    hpcs hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_soundness_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    hε_v6 hQ

/-- Strict sub-unit 64-bit QROM corollary over 32-byte `Cryptix.CertiFRI.P3.Digest`:
`measProb (ForgePinned ...) (runAlg alg (Q + Nv)) < 1` for all `Q + Nv ≤ 2 ^ 64`. -/
theorem qrom64_verifyBatchPinned_digest32_sub_one
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv)) < 1 := by
  let m := qrom_bcs_model_verifyBatchPinned bridge hObs hExtract s₀ M sys θ B multiArity hplain h2
    hmainW hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    hpcs hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_sub_one_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    hε_v6 hQ

/-- Quadratic advantage decay corollary over 32-byte `Cryptix.CertiFRI.P3.Digest`:
for any `s ≤ 64` and `Q + Nv ≤ 2 ^ (64 - s)`,
`measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom64_verifyBatchPinned_digest32_decay
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  let m := qrom_bcs_model_verifyBatchPinned bridge hObs hExtract s₀ M sys θ B multiArity hplain h2
    hmainW hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    hpcs hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_advantage_decay_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    hε_v6 hs hQ

/-- **End-to-End 128-bit QROM Soundness over 64-byte `Cryptix.CertiFRI.P3.Digest64` (`|Digest64| = 2 ^ 512`)**
for both `verifyBatchTensorPinned` (`multiArity = false`) and
`verifyBatchTensorMultiArityPinned` (`multiArity = true`): at `εmax ≤ (3 / 4) / 2 ^ 261` and
`Q + Nv ≤ 2 ^ 128`, `measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 128) ^ 2`. -/
theorem qrom128_verifyBatchPinned_digest64
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest64 K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest64) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest64)
    (θ : ℝ) (B : Bounds) (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v7 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 261)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 128)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest64)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  let m := qrom_bcs_model_verifyBatchPinned bridge hObs hExtract s₀ M sys θ B multiArity hplain h2
    hmainW hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    hpcs hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_soundness_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    hε_v7 hQ

/-- Specialized 64-bit QROM soundness for binary-arity `verifyBatchTensorPinned`
(`multiArity = false`) over 32-byte `Cryptix.CertiFRI.P3.Digest`. -/
theorem qrom64_verifyBatchTensorPinned_digest32
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF Cryptix.CertiFRI.P3.Digest K) (hs : SupportedP M sys v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.pshape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
            hs.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B false attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B false attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 :=
  qrom64_verifyBatchPinned_digest32 bridge hObs hExtract s₀ M sys θ B false hplain h2 hmainW
    hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
    hε_v6 hV alg hO hQ attempt

/-- Specialized 64-bit QROM soundness for variable-arity `verifyBatchTensorMultiArityPinned`
(`multiArity = true`) over 32-byte `Cryptix.CertiFRI.P3.Digest`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_digest32
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF Cryptix.CertiFRI.P3.Digest K) (hs : SupportedP M sys v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B true attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B true attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 :=
  qrom64_verifyBatchPinned_digest32 bridge hObs hExtract s₀ M sys θ B true hplain h2 hmainW
    hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    ⟨hcap, hpcs⟩ hε h0 hε_v6 hV alg hO hQ attempt

end EndToEndPinnedQrom

/-! ## Part 7: Generalized Height/Degree-Guarded QROM Soundness (Arbitrary `sys.maxLogDegree`)

Real decoded wire keys (`Key.toPinnedSystem`) set `sys.maxLogDegree := twoAdicity - logBlowup`
(`30` for inner `v6`, `28` for Endpoint 1), which exceeds the `sys.maxLogDegree ≤ 23` global bound
assumed by the unguarded PCS theorems. This section generalizes `verifyBatchPinnedPrunedSpongeJ_good`,
`ForgePinned`, and the end-to-end compressed-oracle QROM theorems to ANY `Variant` `V` and ANY
guarded `PinPcsState` `Pd` (such as `pinPcsBinH` and `pinPcsMultiH`) with per-header active
log-degree guard `BatchLogDegLE Dmax`. -/

section GeneralizedVariantQrom

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-- Every active trace log-degree in every shard header of `a` is at most `Dmax`. -/
def BatchLogDegLE (Dmax : ℕ) (a : PAttemptPruned F EF D_dig) : Prop :=
  ∀ hdr ∈ a.batch.preamble.headers,
    ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax

/-- Generalized deterministic pinned batch soundness in a good log of `sdoomedPinnedL M sys V θ B Pd`,
for ANY variant `V` and ANY height/challenge-guarded `PinPcsState` `Pd` implying
`pinPcs multiArity M sys θ` along `V` (covering both binary and variable-arity folding and
arbitrary `sys.maxLogDegree`). -/
theorem verifyBatchPinnedPrunedSpongeJ_good_of_variant
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF D_dig) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D_dig K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedPinnedL M sys V θ B Pd) s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : PAttemptPruned F EF D_dig)
    {l₀ : Log (STAnsSponge F EF D_dig K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompPinnedSponge s₀ M sys B multiArity
      (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned
      (a.batch.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true)
    (hcov : BatchCoveredPinned sys B a)
    (hdec : PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ) (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i) :
    ¬ BatchViolatesPinnedJ s₀ M sys θ l f a := by
  set fFS := spongeToFS s₀ f
  set chal := uChallengerTensor fFS M.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg F EF D_dig := batchFirstMessage sys pre
  set pm : RawMsg F EF D_dig := pinnedMessage a.pinned
  have hacc' := hacc
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc'
  have hsz : pre.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, a.batch.proofs[i]? = some proof :=
    fun i hdr hh => ⟨a.batch.proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  have hshardOk : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      shardOkPinned multiArity (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS))) chal sys
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.2
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).1
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1
        (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 i hdr
        (a.pinned.getD i #[]) proof = true := fun i hdr proof hh hp => by
    refine hall ((hdr, proof), i) ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, hp⟩
  have hparts : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees := by
    intro i hdr proof hh hp
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  have hpre : PreOk sys B pre := by
    refine ⟨hcov.covered.shards, fun h hh => ?_, hcov.covered.messages, hcov.covered.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    obtain ⟨proof, hproof⟩ := hproofOf k h hk
    obtain ⟨hshape', hactive', -, hlogs'⟩ := hparts k h proof hk hproof
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.covered.claims h hh).1
      (hcov.covered.claims h hh).2
  have hdec' := hdec hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys pre
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.covered.shards
  have hpinsAll : pinsOk sys pre a.pinned = true := hpinsOk
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hne
  obtain ⟨proof0, hproof0⟩ := hproofOf 0 _ (Array.getElem?_eq_getElem h0)
  have hpm : pm ≠ [] := by
    obtain ⟨hshape0, hactive0, -⟩ := hparts 0 _ _ (Array.getElem?_eq_getElem h0) hproof0
    have hne0 : activeIndices proof0.active ≠ [] := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hnil
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [hnil] at this
      exact absurd this (by decide)
    have hact0 : proof0.active.size = sys.circuits.size := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.2
    exact pinnedMessage_ne_nil hpinsAll (Array.getElem_mem h0) (hactive0 ▸ hact0)
      (hactive0 ▸ hne0) hmainW
  have hpmd : digestsIn pm = [] := digestsIn_pinnedMessage a.pinned
  have hpinsShard : ∀ i hdr, pre.headers[i]? = some hdr →
      shardPinsOk sys hdr.active (a.pinned.getD i #[]) = true := by
    intro i hdr hh
    have hp := hpinsAll
    simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
    obtain ⟨hpsz, hpall⟩ := hp
    have hi : i < pre.headers.size := (Array.getElem?_eq_some_iff.mp hh).1
    have hpi : a.pinned[i]? = some (a.pinned.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    refine hpall (hdr, a.pinned.getD i #[]) (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨hh, hpi⟩
  have hone : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel (pinnedChalsOf s₀ M sys f a).1)
          (pinVals M (a.pinned.getD i #[]))) θ (M.baseRows (spongeCommittedRow l))
          proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2)
          (M.ext.toModel (claimsAccumulator (pinnedChalsOf s₀ M sys f a).2.1
            (pinnedChalsOf s₀ M sys f a).2.2 hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel) ∧
        logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
          ≤ TwoAdicOps.twoAdicity (F := F) ∧
        PinnedTranscript (sdoomedPinnedL M sys V θ B Pd)
          m0 pm l
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2) := by
    intro i hdr proof hh hp
    have hi : i < B.shards :=
      lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hh).1 hcov.covered.shards
    have hk : (a.batch.proofs.toList.take B.shards)[i]? = some proof := by
      rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hp
    obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
      outcome_shardsCompPinnedSponge s₀ M sys B multiArity _ _ _ _ 0 hout i hk
    rw [Nat.zero_add] at hcomp
    set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity M sys
      (proof.withPaths #[] #[]) m0 pm [observeNat i] (a.pinned.getD i #[])
    set ms := fun j => next j (fsTranscriptA fFS next j)
    obtain ⟨hz, hβ, hγ, hs⟩ := pinnedChallenges_ufree M fFS m0 pm (ms := ms) rfl rfl hpm
      (by
        show [Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2)))] = _
        rw [tLastField_fsTranscriptA_S fFS next 1]; rfl)
    have hs' := hs.observe fFS M.toFieldModel (observeNat i)
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, hcl, hcheck⟩ := h
    have hshardIdx : V.shard
        (.ext (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1 :: ([observeNat i] ++ secondMessage proof)) = i :=
      hshardV _ i proof hi
    have hpinsP : shardPinsOk sys proof.active (a.pinned.getD i #[]) = true := by
      rw [← hactive]; exact hpinsShard i hdr hh
    refine shard_goodPinnedSponge s₀ M sys θ B multiArity hcap V hfixed
      hheightOk hθρ hθ1 hP sdoomedPinnedL_nil hgood hf proof m0 pm [observeNat i]
      (a.pinned.getD i #[]) hm0 hpmd (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec' hpre
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).1
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).2.1 _
      (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 (hdr := hdr)
      (by rw [hshardIdx]; exact hh)
      (by rw [hshardIdx, pinsOf_pinnedMessage hpinsAll]) hpinsP hactive hstage1 hlogs
      (by
        rw [hdigs, ← hstage1]
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh), rfl⟩))
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshape _ hz hβ hγ hs' rfl hcheck
  obtain ⟨hdr0, hh0⟩ : ∃ hdr0, pre.headers[0]? = some hdr0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  obtain ⟨-, -, msgs, chals, hPm, hml, hcl3, hraw0, hraw1, hcom0, hzf, hβf, hγf⟩ :=
    hone 0 hdr0 proof0 hh0 hproof0
  have htwoPairs : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) := by
    intro q hq
    obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, -, hlogs⟩ := hparts _ _ _ hh hproof
    obtain ⟨-, htwo, -⟩ := hone _ _ _ hh hproof
    rw [hactive] at hp
    rw [hlogs]
    exact (height_le_logMaxHeight_of_mem (d := M.extData.d) hp).trans htwo
  have hpd := hPm.1 pre (by rw [hraw0]; exact hdec') hpre hcov.rows htwoPairs
  rw [hraw1, pinsOf_pinnedMessage hpinsAll] at hpd
  have htake : (chals.take 3).map (·.field) =
      [tFieldAt chals 0, tFieldAt chals 1, tFieldAt chals 2] := by
    match chals, hcl3 with
    | c0 :: c1 :: c2 :: rest, _ => rfl
  rw [htake, hzf, hβf, hγf] at hpd
  have hd : PinnedDoomed M sys (M.baseRows (spongeCommittedRow l)) θ pre (batchPinVals M a.pinned)
      [M.ext.toModel (pinnedChalsOf s₀ M sys f a).1, M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1,
        M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2] := by
    refine (pinnedDoomed_congr (fun hdr hh => ?_) (fun root hroot => ?_) _ _).mp hpd
    · refine baseRows_congr M ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hh, rfl⟩)
    · refine baseRows_congr M ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs, hroot]
      exact List.mem_append_left _ List.mem_cons_self
  exact fun hviol => hviol (exists_balanced_of_pinnedChecks h2 hplain a.pinned hsz
    (fun i hdr proof hh hp => by
      obtain ⟨hshape, hactive, hstage1, hlogs⟩ := hparts i hdr proof hh hp
      have h := hshardOk i hdr proof hh hp
      simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hres, htwo, -⟩ := hone i hdr proof hh hp
      exact ⟨hshape, hactive, hstage1, hlogs, h.2.1, htwo, hres⟩)
    hd hmsgs hzero)

section ForgeWith

variable {X W Y : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]

/-- Generalized concrete forgery event pairing `ForgePinned` with an attempt filter `P_att`
(e.g. `BatchLogDegLE 23` for decoded production keys with arbitrary `sys.maxLogDegree`). -/
def ForgePinnedWith
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (P_att : PAttemptPruned F EF D_dig → Prop)
    (attempt : X × W → PAttemptPruned F EF D_dig)
    (s : COState (X × W) X Y) : Prop :=
  ForgePinned bridge s₀ M sys θ B multiArity attempt s ∧ P_att (attempt s.1)

omit [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] in
/-- Direct `hForge` discharge for any variant `V` and guarded `PinPcsState` `Pd`. -/
theorem forgePinnedWith_implies_flip_or_collision
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF D_dig) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF D_dig → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ) (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (attempt : X × W → PAttemptPruned F EF D_dig)
    (s : COState (X × W) X Y)
    (hforge : ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt s) :
    DbHasSpongeBad bridge s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedPinnedL M sys V θ B Pd))
      s.2 := by
  by_contra hno
  obtain ⟨⟨f, hf, hacc, hcov, ⟨l₀, b, hout⟩, hviol⟩, hPatt⟩ := hforge
  obtain ⟨l', _, hlu, hcom, hgood⟩ := goodLogSponge_of_not_dbBad bridge
    (sdoomedPinnedL M sys V θ B Pd)
    s₀ (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) s.2 hno
  have hf' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
    hf x y (by rwa [← hlu x])
  have hout' : Outcome (shardsCompPinnedSponge s₀ M sys B multiArity
      (batchFirstMessage sys (attempt s.1).batch.preamble)
      (pinnedMessage (attempt s.1).pinned) (attempt s.1).pinned
      ((attempt s.1).batch.proofs.toList.take B.shards) 0) l' b l' :=
    outcome_of_dlookup_subset hout (fun q y hqy => by rwa [hlu q])
  have hviol' : BatchViolatesPinnedJ s₀ M sys θ l' f (attempt s.1) :=
    (batchViolatesPinnedJ_congr_committedRow s₀ M sys θ hcom f (attempt s.1)).mpr hviol
  exact verifyBatchPinnedPrunedSpongeJ_good_of_variant s₀ M sys θ B multiArity hcap V Pd hP
    hplain h2 hfixed hheightOk hmainW hθρ hθ1 hgood hf' (attempt s.1) hout' hacc hcov
    (hdecV (attempt s.1) hcov hPatt) hshardV hviol'

/-- Generalized `QromBcsLiftingModel D_dig` for any `Variant` `V` and guarded `PinPcsStep` `Pd`
(supporting arbitrary `sys.maxLogDegree`, including real decoded production keys). -/
noncomputable def qrom_bcs_model_verifyBatchPinned_of_pinPcsStep
    [Fintype K] [Fintype D_dig] [Nonempty D_dig]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF D_dig) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF D_dig → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ) (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {V_o : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_o x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_o)
    (Q Nv : ℕ)
    (attempt : X × W → PAttemptPruned F EF D_dig)
    [DecidablePred (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)] :
    QromBcsLiftingModel D_dig where
  C1 := 32
  C2 := 96
  hC1 := by norm_num
  hC2 := by norm_num
  Q := Q
  Nv := Nv
  ε_rbr := εmax
  hε_nonneg := h0
  forgeProb := measProb (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)
    (runAlg alg (Q + Nv))
  hforge_nonneg := measProb_nonneg _ _
  hbound := by
    let _ : DecidablePred (DbHasSpongeBad bridge s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedPinnedL M sys V θ B Pd))) := Classical.decPred _
    have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
      hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
    have hrbr : RbrSound (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
        (collapseDoomed (sdoomedPinnedL M sys V θ B Pd))
        (fun _ => εmax) :=
      rbrSound_collapseDoomed h0
        (fun msgs _ hlen hd m =>
          (fractionLE_sdoomedPinnedL hεpcs hθ0 hθ1 hgap hL hfslots hstep hlen m hd).mono_right
            (hε msgs.length))
        (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
    have himp : ∀ s, ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt s →
        DbHasSpongeBad bridge s₀
          (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
          (collapseDoomed (sdoomedPinnedL M sys V θ B Pd)) s.2 :=
      fun s hs => forgePinnedWith_implies_flip_or_collision bridge s₀ M sys θ B multiArity hcap
        V Pd hP P_att hdecV hshardV hplain h2 hfixed hheightOk hmainW hθρ hθ1 attempt s hs
    have hmono := measProb_mono himp (runAlg alg (Q + Nv))
    have hbad := compressed_oracle_sponge_bad_bound bridge hObs hExtract (s₀ := s₀) hrbr
      (fun _ _ => le_rfl) h0 hV alg hO (Q + Nv)
    have hNcast : ((Q + Nv : ℕ) : ℝ) = (Q + Nv : ℝ) := Nat.cast_add Q Nv
    rw [hNcast] at hbad
    exact hmono.trans hbad

/-- Generalized 64-bit QROM soundness over 32-byte `Cryptix.CertiFRI.P3.Digest` for any `Variant` `V` and
guarded `PinPcsStep` `Pd` (arbitrary `sys.maxLogDegree`):
`measProb (ForgePinnedWith ... P_att ...) (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 64) ^ 2`. -/
theorem qrom64_verifyBatchPinned_digest32_of_pinPcsStep [Fintype K]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V_o : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_o x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_o)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)] :
    measProb (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)
        (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  let m := qrom_bcs_model_verifyBatchPinned_of_pinPcsStep bridge hObs hExtract s₀ M sys θ B
    multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed hheightOk hθ0 hθ1 hgap hL
    hεpcs hfslots hstep hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_soundness_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    hε_v6 hQ

/-- Strict sub-unit (`< 1`) corollary of `qrom64_verifyBatchPinned_digest32_of_pinPcsStep`. -/
theorem qrom64_verifyBatchPinned_digest32_of_pinPcsStep_sub_one [Fintype K]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V_o : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_o x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_o)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)] :
    measProb (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)
        (runAlg alg (Q + Nv)) < 1 := by
  let m := qrom_bcs_model_verifyBatchPinned_of_pinPcsStep bridge hObs hExtract s₀ M sys θ B
    multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed hheightOk hθ0 hθ1 hgap hL
    hεpcs hfslots hstep hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_sub_one_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    hε_v6 hQ

/-- Quadratic advantage decay corollary (`≤ 1 / 2 ^ (2 * s)`) of
`qrom64_verifyBatchPinned_digest32_of_pinPcsStep`. -/
theorem qrom64_verifyBatchPinned_digest32_of_pinPcsStep_decay [Fintype K]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V_o : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_o x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_o)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)] :
    measProb (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)
        (runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  let m := qrom_bcs_model_verifyBatchPinned_of_pinPcsStep bridge hObs hExtract s₀ M sys θ B
    multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed hheightOk hθ0 hθ1 hgap hL
    hεpcs hfslots hstep hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_advantage_decay_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    hε_v6 hs hQ

end ForgeWith

end GeneralizedVariantQrom

/-! ## Part 8: Unconditional Standard-QRO Soundness (Zero Assumed `hAcc`)

Closes the remaining standard-QRO soundness gap completely:
1. Compiles CertiFRI's concrete bounded-query verifier computation `shardsCompPinnedSponge`
   into a concrete `(X → Y)` oracle computation `bridge.compileComp encQuery (batchComp ...)`
   executed by the reversible transcript-recording unitary `verUOfComp` from `StdEquiv.lean`.
2. Proves query-completeness congruence (`batchPinnedPrunedSpongeAccepts_congr_of_outcome`):
   any two `STAnsSponge` oracles agreeing on the `Outcome` log of `shardsCompPinnedSponge`
   make `batchPinnedPrunedSpongeAccepts` return the exact same acceptance verdict (for both
   binary-arity `verifyBatchTensorPinned` and variable-arity `verifyBatchTensorMultiArityPinned`).
3. Defines the purely classical, oracle-independent witness predicate `BatchHasWitness` whose
   negation implies `BatchViolatesPinnedJ` for every log `l` and oracle `f`.
4. Composes `stdQro_classicalVerifier_recording_bound` (Zhandry's recording lemma, sharp error
   `2 * Nv / |Y|`), `measProb_db_liftAdv`, `forgePinnedWith_implies_flip_or_collision`, and
   `compressed_oracle_sponge_bad_bound`, and absorbs `2 * Nv / |Y|` cleanly into
   `((Q + Nv) / 2 ^ 64) ^ 2` (and `< 1` at `Q + Nv ≤ 2 ^ 64`) over 32-byte `Cryptix.CertiFRI.P3.Digest`. -/

section UnconditionalStdQro

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ### 8A. Oracle Bridge & Compiled Verifier Computation -/

/-- Canonical fallback `UTensorAns` (zero field elements and zero bit-slots). -/
def defaultUTensorAns : UTensorAns K fslots slots width :=
  (fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos width⟩)

/-- Canonical fallback answer for `STAnsSponge` on unencoded queries. -/
def defaultAnsSponge :
    ∀ q, STAnsSponge F EF D_dig K fslots slots width q
  | .chal _ _ _ => ((default : D_dig), defaultUTensorAns)
  | .other _ => (default : D_dig)

/-- Decode a single compressed-oracle answer `(x, y)` into an answer for sponge query `q`. -/
def SpongeDbBridge.ansOf {X Y : Type}
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y) (x : X) (y : Y) :
    (q : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig)) →
      STAnsSponge F EF D_dig K fslots slots width q
  | .chal _ _ _ => ((bridge.obs x y).getD default, bridge.extractChal y)
  | .other _ => (bridge.obs x y).getD default

/-- Canonical `STAnsSponge` oracle induced by a classical random oracle `H : X → Y` via
`bridge` and partial query encoder `encQuery`. -/
def SpongeDbBridge.oracleOf {X Y : Type}
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    (H : X → Y) : ∀ q, STAnsSponge F EF D_dig K fslots slots width q :=
  fun q =>
    match encQuery q with
    | some x => bridge.ansOf x (H x) q
    | none => defaultAnsSponge q

/-- Compile any `STAnsSponge` oracle computation `c` into a concrete `(X → Y)` oracle
computation by encoding each query via `encQuery` (falling back to `defaultAnsSponge` without
querying if `encQuery q = none`). -/
def SpongeDbBridge.compileComp {X Y : Type}
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    {α : Type*} :
    OracleComp (STAnsSponge F EF D_dig K fslots slots width) α →
      OracleComp (fun _ : X => Y) α
  | .pure v => .pure v
  | .queryBind q k =>
    match encQuery q with
    | some x => .queryBind x fun y => bridge.compileComp encQuery (k (bridge.ansOf x y q))
    | none => bridge.compileComp encQuery (k (defaultAnsSponge q))

/-- Predicate asserting that every query issued by `c` when executed against `f` lies in the
finite encoded domain of `encQuery`. -/
def CompInDomain {X : Type}
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    {α : Type*} :
    OracleComp (STAnsSponge F EF D_dig K fslots slots width) α →
      (∀ q, STAnsSponge F EF D_dig K fslots slots width q) → Prop
  | .pure _, _ => True
  | .queryBind q k, f => (encQuery q).isSome ∧ CompInDomain encQuery (k (f q)) f

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem compInDomain_bind {X : Type}
    {encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X}
    {α β : Type*} {c : OracleComp (STAnsSponge F EF D_dig K fslots slots width) α}
    {k : α → OracleComp (STAnsSponge F EF D_dig K fslots slots width) β}
    {f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q} :
    CompInDomain encQuery (c.bind k) f ↔
      CompInDomain encQuery c f ∧ CompInDomain encQuery (k (c.run f)) f := by
  induction c with
  | pure v => simp [CompInDomain, OracleComp.bind, OracleComp.run]
  | queryBind q cont ih =>
    simp only [CompInDomain, OracleComp.bind, OracleComp.run, ih, and_assoc]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem queryBound_compileComp {X Y : Type}
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    {α : Type*} :
    ∀ {c : OracleComp (STAnsSponge F EF D_dig K fslots slots width) α} {n : ℕ},
      c.QueryBound n → (bridge.compileComp encQuery c).QueryBound n
  | .pure _, _, _ => trivial
  | .queryBind _ _, 0, hb => False.elim hb
  | .queryBind q k, n + 1, hb => by
    unfold SpongeDbBridge.compileComp
    cases hq : encQuery q with
    | some x =>
      intro y
      exact queryBound_compileComp bridge encQuery (hb (bridge.ansOf x y q))
    | none =>
      exact (queryBound_compileComp bridge encQuery (hb (defaultAnsSponge q))).mono (Nat.le_succ n)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem SpongeDbBridge.decodeEntry_ansOf {X Y : Type}
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    {x : X} {y : Y}
    {q : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig)}
    (hdec : bridge.decQuery x = some q)
    (hobs : (bridge.obs x y).isSome) :
    bridge.decodeEntry x y = some ⟨q, bridge.ansOf x y q⟩ := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hobs
  cases q <;> simp [SpongeDbBridge.decodeEntry, SpongeDbBridge.ansOf, hdec, hd]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
private theorem outcome_of_compileComp_recorded_aux {X Y : Type} [Fintype X] [DecidableEq X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (H : X → Y) (D : X → Option Y)
    {α : Type*} :
    ∀ {c : OracleComp (STAnsSponge F EF D_dig K fslots slots width) α}
      {lX₀ lX₁ : Log (fun _ : X => Y)} {v : α},
      Outcome (bridge.compileComp encQuery c) lX₀ v lX₁ →
      (∀ x y, lX₁.dlookup x = some y → H x = y) →
      (∀ x y, lX₁.dlookup x = some y → D x = some y) →
      CompInDomain encQuery c (bridge.oracleOf encQuery H) →
      ∀ (lS₀ : Log (STAnsSponge F EF D_dig K fslots slots width)),
        (∀ q a, lS₀.dlookup q = some a → bridge.oracleOf encQuery H q = a) →
        (∀ q a, lS₀.dlookup q = some a → (bridge.dbLog D).dlookup q = some a) →
        ∃ lS₁ : Log (STAnsSponge F EF D_dig K fslots slots width),
          Outcome c lS₀ v lS₁ ∧
          (∀ q a, lS₁.dlookup q = some a → bridge.oracleOf encQuery H q = a) ∧
          (∀ q a, lS₁.dlookup q = some a → (bridge.dbLog D).dlookup q = some a)
  | .pure a, _, _, _, houtX, _, _, _, lS₀, hlH, hlD => by
      obtain ⟨rfl, _⟩ := outcome_pure.mp houtX
      exact ⟨lS₀, ⟨rfl, rfl⟩, hlH, hlD⟩
  | .queryBind q k, lX₀, lX₁, v, houtX, hH, hD, hdom, lS₀, hlH, hlD => by
      obtain ⟨hdom_q, hdom_k⟩ := hdom
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdom_q
      unfold SpongeDbBridge.compileComp at houtX
      rw [hx] at houtX
      have hStep : ∃ y lX', lX₁.dlookup x = some y ∧
          Outcome (bridge.compileComp encQuery (k (bridge.ansOf x y q))) lX' v lX₁ := by
        cases hluX : lX₀.dlookup x with
        | some y =>
          rw [outcome_queryBind_of_lookup hluX] at houtX
          exact ⟨y, lX₀, dlookup_of_prefix hluX houtX.prefix, houtX⟩
        | none =>
          rw [outcome_queryBind_of_fresh hluX] at houtX
          obtain ⟨y, hy⟩ := houtX
          have hlu1 : (lX₀ ++ ([⟨x, y⟩] : Log (fun _ : X => Y))).dlookup x = some y := by
            rw [List.dlookup_append, hluX, Option.none_or, List.dlookup_cons_eq]
          exact ⟨y, lX₀ ++ [⟨x, y⟩], dlookup_of_prefix hlu1 hy.prefix, hy⟩
      obtain ⟨y, lX', hlX_x, hout_k⟩ := hStep
      have hHx : H x = y := hH x y hlX_x
      have hDx : D x = some y := hD x y hlX_x
      have hfq : bridge.oracleOf encQuery H q = bridge.ansOf x y q := by
        simp [SpongeDbBridge.oracleOf, hx, hHx]
      rw [hfq] at hdom_k
      have hdecx : bridge.decQuery x = some q := hEnc q x hx
      have hobsx : (bridge.obs x y).isSome := hObsSome x y (by simp [hdecx])
      have hmemD : (⟨q, bridge.ansOf x y q⟩ :
          Sigma (STAnsSponge F EF D_dig K fslots slots width)) ∈ bridge.dbLog D :=
        (bridge.mem_dbLog_iff D _).mpr ⟨x, y, hDx, bridge.decodeEntry_ansOf hdecx hobsx⟩
      have hluD : (bridge.dbLog D).dlookup q = some (bridge.ansOf x y q) :=
        (dlookup_eq_some_iff_of_nodup_fst (bridge.nodup_map_fst_dbLog D)).mpr hmemD
      cases hluS : lS₀.dlookup q with
      | some a =>
        have ha : a = bridge.ansOf x y q := by
          rw [← hfq]
          exact (hlH q a hluS).symm
        subst ha
        obtain ⟨lS₁, houtS, hlH₁, hlD₁⟩ :=
          outcome_of_compileComp_recorded_aux bridge encQuery hEnc hObsSome H D hout_k hH hD hdom_k
            lS₀ hlH hlD
        exact ⟨lS₁, (outcome_queryBind_of_lookup hluS _ _ _).mpr houtS, hlH₁, hlD₁⟩
      | none =>
        have hlH' : ∀ q' a',
            (lS₀ ++ ([⟨q, bridge.ansOf x y q⟩] : Log (STAnsSponge F EF D_dig K fslots slots width))).dlookup q' = some a' →
            bridge.oracleOf encQuery H q' = a' := by
          intro q' a' h'
          rw [List.dlookup_append] at h'
          cases h1 : lS₀.dlookup q' with
          | some a1 =>
            rw [h1, Option.some_or, Option.some.injEq] at h'
            subst h'; exact hlH q' a1 h1
          | none =>
            rw [h1, Option.none_or] at h'
            by_cases hqq' : q' = q
            · subst hqq'
              simp only [List.dlookup_cons_eq, Option.some.injEq] at h'
              rw [← h', hfq]
            · simp [List.dlookup] at h'
              exact absurd h'.1.symm hqq'
        have hlD' : ∀ q' a',
            (lS₀ ++ ([⟨q, bridge.ansOf x y q⟩] : Log (STAnsSponge F EF D_dig K fslots slots width))).dlookup q' = some a' →
            (bridge.dbLog D).dlookup q' = some a' := by
          intro q' a' h'
          rw [List.dlookup_append] at h'
          cases h1 : lS₀.dlookup q' with
          | some a1 =>
            rw [h1, Option.some_or, Option.some.injEq] at h'
            subst h'; exact hlD q' a1 h1
          | none =>
            rw [h1, Option.none_or] at h'
            by_cases hqq' : q' = q
            · subst hqq'
              simp only [List.dlookup_cons_eq, Option.some.injEq] at h'
              rw [← h', hluD]
            · simp [List.dlookup] at h'
              exact absurd h'.1.symm hqq'
        obtain ⟨lS₁, houtS, hlH₁, hlD₁⟩ :=
          outcome_of_compileComp_recorded_aux bridge encQuery hEnc hObsSome H D hout_k hH hD hdom_k
            (lS₀ ++ [⟨q, bridge.ansOf x y q⟩]) hlH' hlD'
        exact ⟨lS₁, (outcome_queryBind_of_fresh hluS _ _ _).mpr ⟨bridge.ansOf x y q, houtS⟩, hlH₁, hlD₁⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- Lift a recorded `(X → Y)` verifier execution outcome (`Outcome (bridge.compileComp encQuery c)`)
to a `STAnsSponge` outcome log `l_ver` whose lookups agree with both `bridge.oracleOf encQuery H`
and `bridge.dbLog D`. -/
theorem outcome_of_compileComp_recorded {X Y : Type} [Fintype X] [DecidableEq X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    {H : X → Y} {D : X → Option Y}
    {α : Type*} {c : OracleComp (STAnsSponge F EF D_dig K fslots slots width) α}
    {lX₁ : Log (fun _ : X => Y)} {v : α}
    (houtX : Outcome (bridge.compileComp encQuery c) [] v lX₁)
    (hH : ∀ x y, lX₁.dlookup x = some y → H x = y)
    (hD : ∀ x y, lX₁.dlookup x = some y → D x = some y)
    (hdom : CompInDomain encQuery c (bridge.oracleOf encQuery H)) :
    ∃ l_ver : Log (STAnsSponge F EF D_dig K fslots slots width),
      Outcome c [] v l_ver ∧
      (∀ q a, l_ver.dlookup q = some a → bridge.oracleOf encQuery H q = a) ∧
      (∀ q a, l_ver.dlookup q = some a → (bridge.dbLog D).dlookup q = some a) :=
  outcome_of_compileComp_recorded_aux bridge encQuery hEnc hObsSome H D houtX hH hD hdom []
    (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)

/-- Concrete verifier query computation for a pinned batch attempt `a`. -/
noncomputable def batchComp (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (multiArity : Bool) (a : PAttemptPruned F EF D_dig) :
    OracleComp (STAnsSponge F EF D_dig K fslots slots width) Bool :=
  shardsCompPinnedSponge s₀ M sys B multiArity
    (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned
    (a.batch.proofs.toList.take B.shards) 0

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardsCompPinnedSponge' (s₀ : D_dig) (M : StarkModel F EF K)
    (sys : System F D_dig) (B : Bounds) (multiArity : Bool) (m0 pm : RawMsg F EF D_dig)
    (pinned : Array (Array (Array EF)))
    (proofs : List (Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))) (i : ℕ) :
    (shardsCompPinnedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B multiArity m0 pm pinned proofs i).QueryBound
      (proofs.length * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  induction proofs generalizing i with
  | nil => exact queryBound_pure _ _
  | cons pproof rest ih =>
    have h : (shardsCompPinnedSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ M sys B multiArity m0 pm pinned (pproof :: rest) i).QueryBound
        (shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          (rest.length * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) + 0)) :=
      (queryBound_shardCompPinnedSponge s₀ M sys B multiArity pproof m0 pm _ _).bind fun _ =>
        (ih (i + 1)).bind fun _ => queryBound_pure _ _
    exact h.mono (by rw [List.length_cons, Nat.succ_mul]; omega)

omit [DecidableEq F] [DecidableEq EF] in
/-- Query bound of `batchComp`: at most `B.shards * shardQueriesPinnedSponge sys B twoAdicity`. -/
theorem queryBound_batchComp (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (B : Bounds) (multiArity : Bool) (a : PAttemptPruned F EF D_dig) :
    (batchComp (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B multiArity a).QueryBound
      (B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  (queryBound_shardsCompPinnedSponge' s₀ M sys B multiArity _ _ _ _ 0).mono
    (Nat.mul_le_mul_right _ (List.length_take_le _ _))

/-! ### 8B. Purely Classical, Oracle-Independent Witness Predicate (`BatchHasWitness`) -/

/-- Oracle-independent witness existence for a pinned batch attempt `a`:
there exists a family of degree-bounded polynomial tuples `w` (one per active `(shard, circuit)`
pair) and some challenges `(z₀, β, γ)` such that every active pair satisfies all circuit
constraints (`¬ CircCFail`), stage-1 projections match the pinned values at `z₀` (`SelPinned`),
and all lookup items across the batch are balanced (`Balanced`).

Its negation `¬ BatchHasWitness M sys a` is a **purely classical, oracle-independent false
statement** implying `BatchViolatesPinnedJ s₀ M sys θ l f a` for EVERY log `l`, oracle `f`, and
proximity parameter `θ`. -/
def BatchHasWitness (M : StarkModel F EF K) (sys : System F D_dig)
    (a : PAttemptPruned F EF D_dig) : Prop :=
  ∃ (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Polynomial K)
    (z₀ β γ : K),
    (∀ q ∈ shardPairs a.batch.preamble,
      (∀ i, (w q.1 q.2.2 i).degree < (2 ^ q.2.1.logDegrees.getD q.2.2.2 0 + 1 : ℕ)) ∧
      ¬ CircCFail M sys q.2.1.logDegrees β γ
        (lookupSum β γ (claimItems M q.2.1.claims))
        (accsOf M a.batch.proofs q.1) q.2.2
        (colsOfTuple (sys.circuits.getD q.2.2.1 default)
          (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
    SelPinned sys a.batch.preamble z₀ (batchPinVals M a.pinned)
      (fun h p => projTuple1 _ (w h p)) ∧
    Balanced (batchItemsJ M sys a.batch.preamble fun h p => projTuple1 _ (w h p))

/-- `¬ BatchHasWitness M sys a` implies `BatchViolatesPinnedJ s₀ M sys θ l f a` for every
log `l`, oracle `f`, and proximity parameter `θ`. -/
theorem batchViolatesPinnedJ_of_not_batchHasWitness
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ)
    (l : Log (STAnsSponge F EF D_dig K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x)
    (a : PAttemptPruned F EF D_dig)
    (hno : ¬ BatchHasWitness M sys a) :
    BatchViolatesPinnedJ s₀ M sys θ l f a := by
  rintro ⟨w, hpairs, hsel, hbal⟩
  exact hno ⟨w,
    M.ext.toModel (pinnedChalsOf s₀ M sys f a).1,
    M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1,
    M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2,
    fun q hq => ⟨(hpairs q hq).1.1, (hpairs q hq).2⟩, hsel, hbal⟩

/-! ### 8C. Query-Completeness Congruence of `batchPinnedPrunedSpongeAccepts` -/

section AcceptCongr

private theorem getElem_of_mapM_id_eq_some {α : Type*} :
    ∀ {xs : List (Option α)} {ys : List α},
      xs.mapM id = some ys →
      ys.length = xs.length ∧
        ∀ (i : ℕ) (hi : i < xs.length) (hi' : i < ys.length), xs[i] = some ys[i]
  | [], ys, h => by
      simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
  | none :: _, _, h => by
      simp [List.mapM_cons, bind, Option.bind] at h
  | some a :: rest, ys, h => by
      simp only [List.mapM_cons, id_eq, bind, Option.bind_some] at h
      cases hr : rest.mapM id with
      | none => simp [hr] at h
      | some tl =>
        simp only [hr, Option.bind_some, Pure.pure, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hget⟩ := getElem_of_mapM_id_eq_some hr
        refine ⟨by simp [hlen], fun i hi hi' => ?_⟩
        cases i with
        | zero => rfl
        | succ j => exact hget j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

private theorem restorePaths_size {T D : Type} {H : MerkleHasher T D} {dims : Array Dimensions}
    {indices : Array ℕ} {rows : Array (Array (Array T))} {proof : PrunedPaths D}
    {paths : Array (List D)}
    (h : Cryptix.CertiFRI.P3.restorePaths H dims indices rows proof = some paths) :
    paths.size = indices.size := by
  unfold Cryptix.CertiFRI.P3.restorePaths at h
  split_ifs at h
  cases hw : Cryptix.CertiFRI.P3.Pruned.walk H dims.toList (Merkle.maxLogHeight dims.toList)
      (Cryptix.CertiFRI.P3.Pruned.leaves H dims.toList (Merkle.maxLogHeight dims.toList)
        (indices.toList.zip (rows.toList.map (·.toList)))) proof.siblingHashes.toList with
  | none => simp [hw] at h
  | some ps =>
    rcases ps with ⟨nodes, rem⟩
    cases rem with
    | cons _ _ => simp [hw] at h
    | nil =>
      simp only [hw] at h
      obtain ⟨a, ha, rfl⟩ : ∃ a, (indices.toList.mapM fun index =>
          ((nodes.flatMap (·.below)).lookup index).map List.reverse) = some a ∧
          a.toArray = paths := by
        simpa [Array.mapM_eq_mapM_toList] using h
      have hsz : ∀ {α β : Type} (f : α → Option β) {l : List α} {r : List β},
          l.mapM f = some r → r.length = l.length := by
        intro α β f l
        induction l with
        | nil =>
          intro r hr
          simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at hr
          subst hr; rfl
        | cons x xs ih =>
          intro r hr
          simp only [List.mapM_cons, bind, Option.bind] at hr
          cases fx : f x with
          | none => simp [fx] at hr
          | some y =>
            simp only [fx] at hr
            cases fr : xs.mapM f with
            | none => simp [fr] at hr
            | some ys =>
              simp only [fr, Pure.pure, Option.some.injEq] at hr
              subst hr
              simp [ih fr]
      rw [List.size_toArray, ← Array.length_toList (xs := indices)]
      exact hsz _ ha

private theorem prunedMmcs_of_restore {T D : Type} [DecidableEq D] {H : MerkleHasher T D}
    {root : D} {dims : Array Dimensions} {indices : Array Nat}
    {openedRows : Array (Array (Array T))} {proof : PrunedPaths D} {paths : Array (List D)}
    (hr : restorePaths H dims indices openedRows proof = some paths)
    (hv : Merkle.verifyOpenings H root dims indices openedRows paths = true) :
    (prunedMmcs H).verifyMultiBatch root dims indices openedRows proof = true := by
  show (match restorePaths H dims indices openedRows proof with
    | some p => Merkle.verifyOpenings H root dims indices openedRows p
    | none => false) = true
  rw [hr]
  exact hv

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem commitChecksMulti_of_open' (friMmcs : Mmcs EF D_dig) {numQueries n : ℕ}
    {arities : List ℕ} {commits : Array D_dig}
    {openings : Array (CommitPhaseStep EF friMmcs.MultiProof)}
    {indices : Array ℕ} {rows : Array (List (Array EF))}
    (h : ∀ i < arities.length,
      ∃ (root : D_dig) (o : CommitPhaseStep EF friMmcs.MultiProof),
        commits[i]? = some root ∧ openings[i]? = some o ∧
        friMmcs.verifyMultiBatch root #[⟨2 ^ arities.getD i 1, n - cumLogArity arities (i + 1)⟩]
          (Array.ofFn (n := numQueries) fun t =>
            indices.getD t.val 0 >>> cumLogArity arities (i + 1))
          (Array.ofFn (n := numQueries) fun t => #[(rows.getD t.val []).getD i #[]])
          o.openingProof = true) :
    commitChecksMulti friMmcs numQueries n arities commits openings indices rows = true := by
  simp only [commitChecksMulti, List.all_eq_true, List.mem_range]
  intro i hi
  obtain ⟨root, o, hroot, ho, hv⟩ := h i hi
  rw [hroot, ho]
  exact hv

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleExt_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb)
    (hans : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms i = Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleExt s = (uChallengerTensor f₂ m).sampleExt s := by
  have h1 := (h.sampleExt f₁ m).1
  have h2 := (h.sampleExt f₂ m).1
  refine Prod.ext ?_ rfl
  rw [h1, h2, hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleBits_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb) (b : ℕ)
    (hans : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms i = Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleBits s b = (uChallengerTensor f₂ m).sampleBits s b := by
  have h1 := (h.sampleBits f₁ m b).1
  have h2 := (h.sampleBits f₂ m b).1
  refine Prod.ext ?_ rfl
  rw [h1, h2, hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleExtMany_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig} :
    ∀ (cnt : ℕ) {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool},
      UAtTensor ms s i (ms i) sq nf nb →
      Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms i = Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms i →
      sampleExtMany (uChallengerTensor f₁ m) cnt s = sampleExtMany (uChallengerTensor f₂ m) cnt s
  | 0, _, _, _, _, _, _, _ => rfl
  | cnt + 1, s, i, nf, nb, sq, h, hans => by
      unfold sampleExtMany
      have hs := uChallengerTensor_sampleExt_congr m h hans
      rw [hs]
      have h' := (h.sampleExt f₂ m).2
      rcases hstep : (uChallengerTensor f₂ m).sampleExt s with ⟨r, s'⟩
      rw [hstep] at h'
      dsimp only
      rw [uChallengerTensor_sampleExtMany_congr m cnt h' hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_checkWitness_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i : ℕ} {cur : RawMsg F EF D_dig}
    (h : UAtTensor ms s i cur false 0 0) (b : ℕ) (w : F)
    (hms : ms i = cur ++ if b = 0 then [] else [.base w])
    (hans : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms i = Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms i) :
    (uChallengerTensor f₁ m).checkWitness s b w = (uChallengerTensor f₂ m).checkWitness s b w := by
  by_cases hb : b = 0
  · simp only [Challenger.checkWitness, hb, ↓reduceIte]; rfl
  · rw [ite_eq_right hb] at hms
    have h' := h.observe f₁ m (.base w)
    rw [← hms] at h'
    have hobs_eq : (uChallengerTensor f₁ m).observe s (.base w) =
        (uChallengerTensor f₂ m).observe s (.base w) := rfl
    have hsb := uChallengerTensor_sampleBits_congr m h' b hans
    unfold Challenger.checkWitness
    simp only [hb, ↓reduceIte, hobs_eq] at hsb ⊢
    change (true && ((uChallengerTensor f₁ m).sampleBits _ b).1 == 0,
        ((uChallengerTensor f₁ m).sampleBits _ b).2) =
      (true && ((uChallengerTensor f₂ m).sampleBits _ b).1 == 0,
        ((uChallengerTensor f₂ m).sampleBits _ b).2)
    rw [hsb]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleIndices_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb) (b count : ℕ)
    (hans : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms i = Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleIndices b count s =
      (uChallengerTensor f₂ m).sampleIndices b count s := by
  rw [h.sampleIndices f₁ m b count, h.sampleIndices f₂ m b count, hans]

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_commitPhase_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    (cpb : ℕ) (commits : Array D_dig) (witnesses : Array F) (i₀ : ℕ) :
    ∀ (r : ℕ) {s : UStateTensor F EF D_dig} {nf nb : ℕ},
      UAtTensor ms s i₀ (ms i₀) true nf nb →
      (∀ i < r, ms (i₀ + 1 + i) = .digest (commits.getD i default) ::
        (if cpb = 0 then [] else [.base (witnesses.getD i 0)])) →
      (∀ i < r, Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms (i₀ + 1 + i) =
        Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms (i₀ + 1 + i)) →
      commitPhase (uChallengerTensor f₁ m) cpb commits witnesses r s =
        commitPhase (uChallengerTensor f₂ m) cpb commits witnesses r s
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, s, nf, nb, h, hms, hans => by
      have hih := uChallengerTensor_commitPhase_congr m cpb commits witnesses i₀ r h
        (fun i hi => hms i (Nat.lt_succ_of_lt hi))
        (fun i hi => hans i (Nat.lt_succ_of_lt hi))
      obtain ⟨_, _, nf', nb', hs⟩ :=
        commitPhase_ufreeTensor f₂ m cpb commits witnesses r i₀
          (fun i hi => hms i (Nat.lt_succ_of_lt hi)) h
      have e : i₀ + r + 1 = i₀ + 1 + r := Nat.add_right_comm i₀ r 1
      have h1 := hs.observe_next f₂ m (.digest (commits.getD r default))
      rw [e] at h1
      have hcw := uChallengerTensor_checkWitness_congr m h1 cpb (witnesses.getD r 0)
        (hms r (Nat.lt_succ_self r)) (hans r (Nat.lt_succ_self r))
      have h2 := (h1.checkWitness f₂ m cpb (witnesses.getD r 0) (hms r (Nat.lt_succ_self r))).2
      have hse := uChallengerTensor_sampleExt_congr m h2 (hans r (Nat.lt_succ_self r))
      unfold commitPhase
      rw [hih]
      change let prev := commitPhase (uChallengerTensor f₂ m) cpb commits witnesses r s
        let s' := (uChallengerTensor f₂ m).observe prev.2.2 (.digest (commits.getD r default))
        let pow := (uChallengerTensor f₁ m).checkWitness s' cpb (witnesses.getD r 0)
        let beta := (uChallengerTensor f₁ m).sampleExt pow.2
        (prev.1.push beta.1, prev.2.1 && pow.1, beta.2) = _
      dsimp only
      rw [hcw, hse]

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_transcriptTail_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    (params : FriParams) (shape : ClaimShape)
    {InputProof CommitProof : Type} (proof : FriProof F EF D_dig InputProof CommitProof)
    (i₀ : ℕ) {s : UStateTensor F EF D_dig}
    (h : UAtTensor ms s i₀ (ms i₀) false 0 0)
    (hpos : 0 < tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
    (hmC : ∀ i < numRounds params shape,
      ms (i₀ + 1 + i) = .digest (proof.commitPhaseCommits.getD i default) ::
        (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD i 0)]))
    (hmF : ms (i₀ + 1 + numRounds params shape) =
      finalMessage (numRounds params shape) proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (hfinal : proof.finalPoly.size ≠ 0)
    (hans : ∀ j ≤ numRounds params shape + 1,
      Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms (i₀ + j) =
        Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms (i₀ + j)) :
    transcriptTailTensor (uChallengerTensor f₁ m) s params shape proof =
      transcriptTailTensor (uChallengerTensor f₂ m) s params shape proof := by
  have hsched : TensorSchedule.sample (uChallengerTensor f₁ m) s (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) =
      TensorSchedule.sample (uChallengerTensor f₂ m) s (maxWidth shape)
        (maxOpeningsPerHeight params.logBlowup shape) := by
    unfold TensorSchedule.sample
    dsimp only
    have h1 := uChallengerTensor_sampleExtMany_congr m (tensorNumChallenges (maxWidth shape))
      h (by simpa using hans 0 (Nat.zero_le _))
    rw [h1]
    have hs1 := (h.sampleExtMany f₂ m (tensorNumChallenges (maxWidth shape))).2
    have h2 := uChallengerTensor_sampleExtMany_congr m
      (tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
      hs1 (by simpa using hans 0 (Nat.zero_le _))
    rw [h2]
  obtain ⟨_, _, _, _, h1⟩ :=
    tensorSchedule_ufreeTensor f₂ m (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) i₀ hpos h
  have hcom := uChallengerTensor_commitPhase_congr (f₁ := f₁) (f₂ := f₂) m params.commitPowBits
    proof.commitPhaseCommits proof.commitPowWitnesses i₀ (numRounds params shape) h1 hmC
    (fun i hi => by
      rw [show i₀ + 1 + i = i₀ + (i + 1) by omega]
      exact hans (i + 1) (by omega))
  obtain ⟨_, _, nf, nb, h2⟩ :=
    commitPhase_ufreeTensor f₂ m params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses (numRounds params shape) i₀ hmC h1
  have hne : finalMessage (F := F) (D := D_dig) (numRounds params shape) proof.finalPoly ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [finalMessage, List.length_append, List.length_map, Array.length_toList,
      List.length_replicate, List.length_nil] at hlen
    omega
  have e : i₀ + numRounds params shape + 1 = i₀ + 1 + numRounds params shape :=
    Nat.add_right_comm i₀ (numRounds params shape) 1
  have h3 := h2.observeAll_next f₂ m hne
  rw [e] at h3
  have hansF : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms (i₀ + 1 + numRounds params shape) =
      Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms (i₀ + 1 + numRounds params shape) := by
    have := hans (numRounds params shape + 1) le_rfl
    rw [show i₀ + (numRounds params shape + 1) = i₀ + 1 + numRounds params shape by omega] at this
    exact this
  have hcw := uChallengerTensor_checkWitness_congr m h3 params.queryPowBits proof.queryPowWitness
    hmF hansF
  have h4 := (h3.checkWitness f₂ m params.queryPowBits proof.queryPowWitness hmF).2
  have hidx := uChallengerTensor_sampleIndices_congr m h4 (logMaxHeight params.logBlowup shape)
    params.numQueries hansF
  unfold transcriptTailTensor
  dsimp only
  rw [hsched, hcom]
  have hobsAll_eq : ∀ s' l', (uChallengerTensor f₁ m).observeAll s' l' =
      (uChallengerTensor f₂ m).observeAll s' l' := fun _ _ => rfl
  simp only [hobsAll_eq] at hcw ⊢
  rw [hcw, hidx]

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_transcriptTailMulti_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    {InputProof CommitProof : Type} (proof : FriProof F EF D_dig InputProof CommitProof)
    (i₀ : ℕ) {s : UStateTensor F EF D_dig}
    (h : UAtTensor ms s i₀ (ms i₀) false 0 0)
    (hpos : 0 < tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
    (hmC : ∀ i < arities.length,
      ms (i₀ + 1 + i) = .digest (proof.commitPhaseCommits.getD i default) ::
        (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD i 0)]))
    (hmF : ms (i₀ + 1 + arities.length) =
      finalMessageMulti arities proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (hfinal : proof.finalPoly.size ≠ 0)
    (hans : ∀ j ≤ arities.length + 1,
      Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms (i₀ + j) =
        Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms (i₀ + j)) :
    transcriptTailTensorMulti (uChallengerTensor f₁ m) s params shape arities proof =
      transcriptTailTensorMulti (uChallengerTensor f₂ m) s params shape arities proof := by
  have hsched : TensorSchedule.sample (uChallengerTensor f₁ m) s (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) =
      TensorSchedule.sample (uChallengerTensor f₂ m) s (maxWidth shape)
        (maxOpeningsPerHeight params.logBlowup shape) := by
    unfold TensorSchedule.sample
    dsimp only
    have h1 := uChallengerTensor_sampleExtMany_congr m (tensorNumChallenges (maxWidth shape))
      h (by simpa using hans 0 (Nat.zero_le _))
    rw [h1]
    have hs1 := (h.sampleExtMany f₂ m (tensorNumChallenges (maxWidth shape))).2
    have h2 := uChallengerTensor_sampleExtMany_congr m
      (tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
      hs1 (by simpa using hans 0 (Nat.zero_le _))
    rw [h2]
  obtain ⟨_, _, _, _, h1⟩ :=
    tensorSchedule_ufreeTensor f₂ m (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) i₀ hpos h
  have hcom := uChallengerTensor_commitPhase_congr (f₁ := f₁) (f₂ := f₂) m params.commitPowBits
    proof.commitPhaseCommits proof.commitPowWitnesses i₀ arities.length h1 hmC
    (fun i hi => by
      rw [show i₀ + 1 + i = i₀ + (i + 1) by omega]
      exact hans (i + 1) (by omega))
  obtain ⟨_, _, nf, nb, h2⟩ :=
    commitPhase_ufreeTensor f₂ m params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses arities.length i₀ hmC h1
  have hne : finalMessageMulti (F := F) (D := D_dig) arities proof.finalPoly ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [finalMessageMulti, List.length_append, List.length_map, Array.length_toList,
      List.length_nil] at hlen
    omega
  have e : i₀ + arities.length + 1 = i₀ + 1 + arities.length :=
    Nat.add_right_comm i₀ arities.length 1
  have h3 := h2.observeAll_next f₂ m hne
  rw [e] at h3
  have hansF : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms (i₀ + 1 + arities.length) =
      Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms (i₀ + 1 + arities.length) := by
    have := hans (arities.length + 1) le_rfl
    rw [show i₀ + (arities.length + 1) = i₀ + 1 + arities.length by omega] at this
    exact this
  have hcw := uChallengerTensor_checkWitness_congr m h3 params.queryPowBits proof.queryPowWitness
    hmF hansF
  have h4 := (h3.checkWitness f₂ m params.queryPowBits proof.queryPowWitness hmF).2
  have hidx := uChallengerTensor_sampleIndices_congr m h4 (logMaxHeight params.logBlowup shape)
    params.numQueries hansF
  unfold transcriptTailTensorMulti
  dsimp only
  rw [hsched, hcom]
  have hobsAll_eq : ∀ s' l', (uChallengerTensor f₁ m).observeAll s' l' =
      (uChallengerTensor f₂ m).observeAll s' l' := fun _ _ => rfl
  simp only [hobsAll_eq] at hcw ⊢
  rw [hcw, hidx]

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `inputChecks` under binary `modelParams` from `f₁` to `f₂`. -/
private theorem inputChecks_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF)
    (inPaths comPaths : Array (Array (List D_dig)))
    (inL : List (Array (List D_dig)))
    (idxM : Fin (modelParams M.toFieldModel sys.fri
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      (M.wellFormed sys.fri _ htwo)).queries → ℕ)
    (msgM : ℕ → Compiled.Msg K D_dig
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length)
    (hmsg0 : msgM 0 = view M.toFieldModel sys.fri
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      (messages sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
        (claimPoints (openingClaimsPinned sys pproof ζ z0 pins))
        (claimValues (openingClaimsPinned sys pproof ζ z0 pins)) pproof.openingProof 0))
    (hidxM : ∀ k, idxM k = ch.indices.getD k.val 0)
    (hinPruned₁ : inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
      pproof.openingProof.inputOpenings ch.indices = true)
    (hinArr : inL.toArray = inPaths)
    (hinM : (List.map (fun b : Fin (modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).batches =>
      (restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
        ((modelParams M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (M.wellFormed sys.fri _ htwo)).dims b)
        (Array.ofFn fun k => idxM k >>>
          ((modelParams M.toFieldModel sys.fri
            (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
            (M.wellFormed sys.fri _ htwo)).n -
            Merkle.maxLogHeight ((modelParams M.toFieldModel sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
              (M.wellFormed sys.fri _ htwo)).dims b).toList))
        (Array.ofFn ((modelProof M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths #[] #[]).openingProof).inputRows b))
        (match pproof.openingProof.inputOpenings[b.val]? with
          | some o => o.openingProof | none => ⟨#[]⟩)).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂))
      (List.finRange _)).mapM id = some inL)
    (hverIn₂ : ∀ b : Fin (modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).batches,
      Merkle.verifyOpenings (hasherOf (spongeToFS s₀ f₂)) ((msgM 0).inputRoots b)
        ((modelParams M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (M.wellFormed sys.fri _ htwo)).dims b)
        (Array.ofFn fun k => idxM k >>>
          ((modelParams M.toFieldModel sys.fri
            (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
            (M.wellFormed sys.fri _ htwo)).n -
            Merkle.maxLogHeight ((modelParams M.toFieldModel sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
              (M.wellFormed sys.fri _ htwo)).dims b).toList))
        (Array.ofFn ((modelProof M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths inPaths comPaths).openingProof).inputRows b))
        (Array.ofFn ((modelProof M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths inPaths comPaths).openingProof).inputPaths b)) = true) :
    inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
      pproof.openingProof.inputOpenings ch.indices = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  let claims := openingClaimsPinned sys pproof ζ z0 pins
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf fFS₂ := (hasherOf_spongeToFS s₀ f₂).symm
  obtain ⟨hinLen, hinGet⟩ := getElem_of_mapM_id_eq_some hinM
  refine Exec.CompletenessChecks.inputChecks_of_open
    (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂))) fun b hb => ?_
  have hbP : b < P.batches := hb
  simp only [Fri.inputChecks, List.all_eq_true, List.mem_range] at hinPruned₁
  have hb1 := hinPruned₁ b hb
  split at hb1
  · next root o hroot ho =>
    obtain ⟨_, _, hver1⟩ := prunedMmcs_accepts hb1
    obtain ⟨hrowsSz, _⟩ := Exec.Checks.size_of_verifyOpenings hver1
    rw [Array.size_ofFn] at hrowsSz
    have ho' : pproof.openingProof.inputOpenings[b]? = some (o : BatchOpening F (PrunedPaths D_dig)) := ho
    have ho0 : (pproof.withPaths #[] #[]).openingProof.inputOpenings[b]? =
        some { openedValues := o.openedValues, openingProof := #[] } := by
      dsimp only [Proof.withPaths]; rw [Array.getElem?_mapIdx, ho']; rfl
    have hrowsEq : Array.ofFn
          ((modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths #[] #[]).openingProof).inputRows ⟨b, hbP⟩) =
        o.openedValues.map fun r => r.map fun row => row.map M.base.toModel :=
      Exec.Checks.ofFn_inputRows M.toFieldModel sys.fri shape ⟨b, hbP⟩ ho0 hrowsSz
    have hidx_eq : (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList)) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>>
            (logMaxHeight sys.fri.logBlowup shape -
              Merkle.maxLogHeight (batchDims sys.fri.logBlowup (shape.getD b [])).toList)) := by
      congr 1; funext k; rw [hidxM k]; rfl
    have hrest_b := hinGet b
      (by rw [List.length_map, List.length_finRange]; exact hbP)
      (by rw [hinLen, List.length_map, List.length_finRange]; exact hbP)
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, run_restorePathsM,
      hhash₂, ho'] at hrest_b
    let paths := inL[b]'(by rw [hinLen, List.length_map, List.length_finRange]; exact hbP)
    have hrest_in : restorePaths (inputHasher M.toFieldModel (hasherOf fFS₂))
        (batchDims sys.fri.logBlowup (shape.getD b []))
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>>
            (logMaxHeight sys.fri.logBlowup shape -
              Merkle.maxLogHeight (batchDims sys.fri.logBlowup (shape.getD b [])).toList))
        o.openedValues o.openingProof = some paths :=
      (restorePaths_map M.base.toModel (hasherOf fFS₂) _ _ _ _).trans
        (by rw [← hrowsEq, ← hidx_eq]; exact hrest_b)
    have hpaths_eq : inPaths.getD b #[] = paths := by
      rw [← hinArr, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_eq_getElem (by rw [hinLen, List.length_map, List.length_finRange]; exact hbP),
        Option.getD_some]
    have hoU : (pproof.withPaths inPaths comPaths).openingProof.inputOpenings[b]? =
        some (BatchOpening.mk o.openedValues paths) := by
      dsimp only [Proof.withPaths]
      rw [Array.getElem?_mapIdx, ho']
      dsimp only [Option.map]
      rw [hpaths_eq]
    have hpathsSz : paths.size = P.queries := by
      have h1 := restorePaths_size hrest_b
      simpa using h1
    have hver_b : Merkle.verifyOpenings (hasherOf fFS₂) ((msgM 0).inputRoots ⟨b, hb⟩)
        (batchDims sys.fri.logBlowup (shape.getD b []))
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList))
        (Array.ofFn ((modelProof M.toFieldModel sys.fri shape
          (pproof.withPaths inPaths comPaths).openingProof).inputRows ⟨b, hbP⟩))
        (Array.ofFn ((modelProof M.toFieldModel sys.fri shape
          (pproof.withPaths inPaths comPaths).openingProof).inputPaths ⟨b, hbP⟩)) = true :=
      hverIn₂ ⟨b, hbP⟩
    have hroot_eq : (msgM 0).inputRoots ⟨b, hb⟩ = root := by
      rw [hmsg0]
      simp only [view, messages, ite_true, Exec.Checks.digestsIn_firstMessage,
        List.getD_eq_getElem?_getD, Array.getElem?_toList, hroot, Option.getD_some]
    have hrowsEqU : Array.ofFn
          ((modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).inputRows ⟨b, hbP⟩) =
        o.openedValues.map fun r => r.map fun row => row.map M.base.toModel :=
      Exec.Checks.ofFn_inputRows M.toFieldModel sys.fri shape ⟨b, hbP⟩ hoU hrowsSz
    have hpathsEqU : Array.ofFn
          ((modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).inputPaths ⟨b, hbP⟩) =
        paths :=
      Exec.Checks.ofFn_inputPaths M.toFieldModel sys.fri shape ⟨b, hbP⟩ hoU hpathsSz
    rw [hroot_eq, hrowsEqU, hpathsEqU, hidx_eq] at hver_b
    refine ⟨root, o, hroot, ho, ?_⟩
    exact prunedMmcs_of_restore hrest_in
      ((Exec.Checks.verifyOpenings_inputHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
        hver_b)
  · exact absurd hb1 (by simp)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem commitRowTensor_congr_bin {P : Compiled.Params K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf₁ pf₂ : Compiled.Proof K D_dig P.batches P.queries}
    (hir : pf₁.inputRows = pf₂.inputRows) (hsib : pf₁.siblings = pf₂.siblings)
    (msg₀ : Compiled.Msg K D_dig P.batches) (r : TensorChal K W Mopen)
    (β : ℕ → K) (index : ℕ) (t : Fin P.queries) :
    ∀ i, P.commitRowTensor W Mopen coord pf₁ msg₀ r β index t i =
      P.commitRowTensor W Mopen coord pf₂ msg₀ r β index t i := by
  have hop : P.opened pf₁ t = P.opened pf₂ t := by
    funext j k
    unfold Compiled.Params.opened
    rw [hir]
  have hfold : ∀ i, P.foldedTensor W Mopen coord pf₁ msg₀ r β index t i =
      P.foldedTensor W Mopen coord pf₂ msg₀ r β index t i := by
    intro i
    induction i with
    | zero => rw [P.foldedTensor_zero, P.foldedTensor_zero, hop]
    | succ i ih =>
      rw [P.foldedTensor_succ, P.foldedTensor_succ, hop]
      have hcr : P.commitRowTensor W Mopen coord pf₁ msg₀ r β index t i =
          P.commitRowTensor W Mopen coord pf₂ msg₀ r β index t i := by
        unfold Compiled.Params.commitRowTensor
        rw [ih, hsib]
      rw [hcr]
  intro i
  unfold Compiled.Params.commitRowTensor
  rw [hfold i, hsib]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem commitRowTensor_congr_multi {P : Compiled.MultiParams K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf₁ pf₂ : Compiled.MultiProof K D_dig P.batches P.queries}
    (hir : pf₁.inputRows = pf₂.inputRows) (hsib : pf₁.siblings = pf₂.siblings)
    (msg₀ : Compiled.Msg K D_dig P.batches) (r : TensorChal K W Mopen)
    (β : ℕ → K) (index : ℕ) (t : Fin P.queries) :
    ∀ i, P.commitRowTensor W Mopen coord pf₁ msg₀ r β index t i =
      P.commitRowTensor W Mopen coord pf₂ msg₀ r β index t i := by
  have hop : P.opened pf₁ t = P.opened pf₂ t := by
    funext j k
    unfold Compiled.MultiParams.opened
    rw [hir]
  have hfold : ∀ i, P.foldedTensor W Mopen coord pf₁ msg₀ r β index t i =
      P.foldedTensor W Mopen coord pf₂ msg₀ r β index t i := by
    intro i
    induction i with
    | zero => rw [P.foldedTensor_zero, P.foldedTensor_zero, hop]
    | succ i ih =>
      rw [P.foldedTensor_succ, P.foldedTensor_succ, hop]
      have hcr : P.commitRowTensor W Mopen coord pf₁ msg₀ r β index t i =
          P.commitRowTensor W Mopen coord pf₂ msg₀ r β index t i := by
        unfold Compiled.MultiParams.commitRowTensor
        rw [ih, hsib]
      rw [hcr]
  intro i
  unfold Compiled.MultiParams.commitRowTensor
  rw [hfold i, hsib]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract per-batch input `Merkle.verifyOpenings` checks from binary `P.verifyWithTensor`. -/
private theorem verifyWithTensor_bin_input_of_run {P : Compiled.Params K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.Proof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : TensorChal K W Mopen} {β : ℕ → K} {idx : Fin P.queries → ℕ}
    {g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT β idx).run g =
      true) :
    ∀ b : Fin P.batches,
      Merkle.verifyOpenings (hasherOf g) ((msg 0).inputRoots b) (P.dims b)
        (Array.ofFn fun t => idx t >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn (pf.inputRows b)) (Array.ofFn (pf.inputPaths b)) = true := by
  have h' := (P.run_verifyWithTensor W Mopen coord g pf msg rT β idx).symm.trans h
  have hin := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h').1).1
  exact fun b => List.all_eq_true.mp hin b (List.mem_finRange b)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract per-round commit `Merkle.verifyOpenings` checks from binary `P.verifyWithTensor`. -/
private theorem verifyWithTensor_bin_commit_of_run {P : Compiled.Params K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.Proof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : TensorChal K W Mopen} {β : ℕ → K} {idx : Fin P.queries → ℕ}
    {g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT β idx).run g =
      true) :
    ∀ i < P.rounds,
      Merkle.verifyOpenings (hasherOf g) (msg (i + 1)).commitRoot (P.commitDims i)
        (Array.ofFn fun t => idx t >>> (i + 1))
        (Array.ofFn fun t => #[P.encRow #[(P.commitRowTensor W Mopen coord pf (msg 0) rT β (idx t) t i).1,
          (P.commitRowTensor W Mopen coord pf (msg 0) rT β (idx t) t i).2]])
        (Array.ofFn (pf.commitPaths i)) = true := by
  have h' := (P.run_verifyWithTensor W Mopen coord g pf msg rT β idx).symm.trans h
  have hcom := ((Bool.and_eq_true _ _).mp h').2
  exact fun i hi => List.all_eq_true.mp hcom i (List.mem_range.mpr hi)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract per-batch input `Merkle.verifyOpenings` checks from multi-arity `P.verifyWithTensor`. -/
private theorem verifyWithTensor_multi_input_of_run {P : Compiled.MultiParams K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.MultiProof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : TensorChal K W Mopen} {β : ℕ → K} {idx : Fin P.queries → ℕ}
    {g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT β idx).run g =
      true) :
    ∀ b : Fin P.batches,
      Merkle.verifyOpenings (hasherOf g) ((msg 0).inputRoots b) (P.dims b)
        (Array.ofFn fun t => idx t >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn (pf.inputRows b)) (Array.ofFn (pf.inputPaths b)) = true := by
  have h' := (P.run_verifyWithTensor W Mopen coord g pf msg rT β idx).symm.trans h
  have hin := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h').1).1
  exact fun b => List.all_eq_true.mp hin b (List.mem_finRange b)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract per-round commit `Merkle.verifyOpenings` checks from multi-arity `P.verifyWithTensor`. -/
private theorem verifyWithTensor_multi_commit_of_run {P : Compiled.MultiParams K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.MultiProof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : TensorChal K W Mopen} {β : ℕ → K} {idx : Fin P.queries → ℕ}
    {g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT β idx).run g =
      true) :
    ∀ i < P.rounds,
      Merkle.verifyOpenings (hasherOf g) (msg (i + 1)).commitRoot (P.commitDims i)
        (Array.ofFn fun t => idx t >>> P.cum (i + 1))
        (Array.ofFn fun t => #[P.encRow (P.commitRowTensor W Mopen coord pf (msg 0) rT β (idx t) t i)])
        (Array.ofFn (pf.commitPaths i)) = true := by
  have h' := (P.run_verifyWithTensor W Mopen coord g pf msg rT β idx).symm.trans h
  have hcom := ((Bool.and_eq_true _ _).mp h').2
  exact fun i hi => List.all_eq_true.mp hcom i (List.mem_range.mpr hi)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Per-round commit-path restoration list for binary `modelParams` over an abstract `shape`. -/
private noncomputable def comRestoreListBin
    (M : StarkModel F EF K) (sys : System F D_dig) (shape : ClaimShape)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (msg0 : Compiled.Msg K D_dig shape.length)
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x) :
    List (Option (Array (List D_dig))) :=
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  let basePf := modelProof M.toFieldModel sys.fri shape (pproof.withPaths #[] #[]).openingProof
  List.map (fun i : ℕ =>
    (restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
      (P.commitDims i)
      (Array.ofFn fun k : Fin P.queries => idxM k >>> (i + 1))
      (Array.ofFn fun k : Fin P.queries =>
        #[P.encRow #[(P.commitRowTensor W Mopen (tensorCoord sys.fri shape) basePf msg0 rT βM
            (idxM k) k i).1,
          (P.commitRowTensor W Mopen (tensorCoord sys.fri shape) basePf msg0 rT βM
            (idxM k) k i).2]])
      (match pproof.openingProof.commitPhaseOpenings[i]? with
        | some o => o.openingProof | none => ⟨#[]⟩)).run g)
    (List.range P.rounds)

omit [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Compiled binary tensor verifier execution over an abstract `shape`. -/
private noncomputable def verBinRun
    (M : StarkModel F EF K) (sys : System F D_dig) (shape : ClaimShape)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (inPaths comPaths : Array (Array (List D_dig)))
    (msgM : ℕ → Compiled.Msg K D_dig shape.length)
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x) : Bool :=
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
    (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
    (tensorCoord sys.fri shape)
    (modelProof M.toFieldModel sys.fri shape
      (pproof.withPaths inPaths comPaths).openingProof)
    msgM rT βM idxM).run g

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Binary pinned message view at round `j`. -/
private noncomputable def pinnedMsgBin
    (M : StarkModel F EF K) (sys : System F D_dig)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (ζ z0 : EF) (pins : Array (Array EF)) (j : ℕ) :
    Compiled.Msg K D_dig (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length :=
  let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  let claims := openingClaimsPinned sys pproof ζ z0 pins
  view M.toFieldModel sys.fri shape
    (messages sys.fri shape (claims.map (·.commitment)) (claimPoints claims)
      (claimValues claims) pproof.openingProof j)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Multi-arity pinned message view at round `j`. -/
private noncomputable def pinnedMsgMulti
    (M : StarkModel F EF K) (sys : System F D_dig)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (ζ z0 : EF) (pins : Array (Array EF)) (j : ℕ) :
    Compiled.Msg K D_dig (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length :=
  let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let claims := openingClaimsPinned sys pproof ζ z0 pins
  viewMulti M.toFieldModel sys.fri shape arities
    (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
      (claimValues claims) pproof.openingProof j)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Per-round commit-path restoration list for multi-arity `modelParamsMulti` over an abstract
`shape`. -/
private noncomputable def comRestoreListMulti
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (shape : ClaimShape)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (msg0 : Compiled.Msg K D_dig shape.length)
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x) :
    List (Option (Array (List D_dig))) :=
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  let pf0 := modelProofMulti M.toFieldModel sys.fri shape (pproof.withPaths #[] #[]).openingProof
  List.map (fun i : ℕ =>
    (restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
      (P.commitDims i)
      (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1))
      (Array.ofFn fun k : Fin P.queries =>
        #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities) pf0 msg0 rT
          βM (idxM k) k i)])
      (match pproof.openingProof.commitPhaseOpenings[i]? with
        | some o => o.openingProof | none => ⟨#[]⟩)).run g)
    (List.range P.rounds)

omit [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Compiled multi-arity tensor verifier execution over an abstract `shape`. -/
private noncomputable def verMultiRun
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (shape : ClaimShape)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (inPaths comPaths : Array (Array (List D_dig)))
    (msgM : ℕ → Compiled.Msg K D_dig shape.length)
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x) : Bool :=
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
    (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
    (tensorCoordMulti sys.fri shape arities)
    (modelProofMulti M.toFieldModel sys.fri shape
      (pproof.withPaths inPaths comPaths).openingProof)
    msgM rT βM idxM).run g

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem verifyOpenings_eq_true_of_eq {α D : Type} [DecidableEq D]
    (h : MerkleHasher α D) {r₁ r₂ : D} {d₁ d₂ : Array Dimensions} {i₁ i₂ : Array ℕ}
    {rows₁ rows₂ : Array (Array (Array α))} {p₁ p₂ : Array (List D)}
    (hr : r₁ = r₂) (hd : d₁ = d₂) (hi : i₁ = i₂) (hrows : rows₁ = rows₂) (hp : p₁ = p₂)
    (hv : Merkle.verifyOpenings h r₁ d₁ i₁ rows₁ p₁ = true) :
    Merkle.verifyOpenings h r₂ d₂ i₂ rows₂ p₂ = true := by
  subst hr; subst hd; subst hi; subst hrows; subst hp; exact hv

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `commitChecks` under binary `modelParams` from `f₁` to `f₂`. -/
private theorem commitChecks_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (shape : ClaimShape)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (coms : Array D_dig) (pts vals : Array EF) (ch : TensorChallenges EF)
    (inPaths comPaths : Array (Array (List D_dig)))
    (comL : List (Array (List D_dig)))
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K)
    (idxM : Fin sys.fri.numQueries → ℕ)
    (msgM : ℕ → Compiled.Msg K D_dig shape.length)
    (hmsgM : ∀ j, msgM j = view M.toFieldModel sys.fri shape
      (messages sys.fri shape coms pts vals pproof.openingProof j))
    (hfs : Fri.shapeOk (F := F) sys.fri shape coms pts vals pproof.openingProof = true)
    (hag0 : AgreesTensor M.toFieldModel sys.fri shape coms pts vals
      (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM)
    (hok_all : ∀ k : Fin sys.fri.numQueries,
      (queryResultTensor (F := F) sys.fri shape pts vals
        (pproof.withPaths #[] #[]).openingProof ch k.val).ok = true)
    (hcomPruned₁ : commitChecks (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (numRounds sys.fri shape)
      pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch k.val).map
          (·.rows)) = true)
    (hcomArr : comL.toArray = comPaths)
    (hcomM : (comRestoreListBin M sys shape pproof htwo (msgM 0) rT βM idxM
      (Cryptix.CertiFRI.Sponge.projHashFun f₂)).mapM id = some comL)
    (hverRun₂ : verBinRun M sys shape pproof htwo inPaths comPaths msgM rT βM idxM
      (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true) :
    commitChecks (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (numRounds sys.fri shape)
      pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch k.val).map
          (·.rows)) = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf fFS₂ := (hasherOf_spongeToFS s₀ f₂).symm
  have hfs0 : Fri.shapeOk (F := F) sys.fri shape coms pts vals
      (pproof.withPaths #[] #[]).openingProof = true := by
    rw [withPaths_friShapeOk]; exact hfs
  unfold comRestoreListBin at hcomM
  obtain ⟨hcomLen, hcomGet⟩ := getElem_of_mapM_id_eq_some hcomM
  unfold verBinRun at hverRun₂
  have hverCom₂ := verifyWithTensor_bin_commit_of_run hverRun₂
  refine Exec.CompletenessChecks.commitChecks_of_open
    (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) fun i hi => ?_
  have hiP : i < P.rounds := hi
  simp only [Fri.commitChecks, List.all_eq_true, List.mem_range] at hcomPruned₁
  have hci := hcomPruned₁ i hi
  split at hci
  · next root o hroot ho =>
    let oP : CommitPhaseStep EF (PrunedPaths D_dig) := o
    have ho' : pproof.openingProof.commitPhaseOpenings[i]? = some oP := ho
    have hrowsEq :
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[#[((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
              k.val).rows.getD i (0, 0)).1,
              ((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
              k.val).rows.getD i (0, 0)).2]]).map
          (fun r => r.map fun row => Compiled.encRow M.leafEnc (row.map M.ext.toModel)) =
        Array.ofFn fun k : Fin P.queries =>
          #[P.encRow #[(P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape (pproof.withPaths #[] #[]).openingProof)
              (msgM 0) rT βM (idxM k) k i).1,
            (P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape (pproof.withPaths #[] #[]).openingProof)
              (msgM 0) rT βM (idxM k) k i).2]] := by
      rw [Exec.Checks.map_ofFn_pair_enc]
      congr 1; funext k
      have hqr := rows_queryResultTensor M.toFieldModel sys.fri shape
        (M.wellFormed sys.fri shape htwo) hfs0 hag0 k (hok_all k) hiP
      rw [withPaths_queryResultTensor] at hqr
      exact congrArg (fun p : K × K => #[Compiled.encRow M.leafEnc #[p.1, p.2]]) hqr
    have hidx_eq : (Array.ofFn fun k : Fin P.queries => idxM k >>> (i + 1)) =
        (Array.ofFn (n := sys.fri.numQueries) fun k => ch.indices.getD k.val 0 >>> (i + 1)) := by
      congr 1; funext k; rw [hag0.index k]
    have hrest_i := hcomGet i
      (by rw [List.length_map, List.length_range]; exact hiP)
      (by rw [hcomLen, List.length_map, List.length_range]; exact hiP)
    simp only [List.getElem_map, List.getElem_range, run_restorePathsM, hhash₂, ho'] at hrest_i
    let paths := comL[i]'(by rw [hcomLen, List.length_map, List.length_range]; exact hiP)
    have hrest_com : restorePaths (friHasher M.toFieldModel (hasherOf fFS₂))
        #[⟨2, logMaxHeight sys.fri.logBlowup shape - i - 1⟩]
        (Array.ofFn (n := sys.fri.numQueries) fun k => ch.indices.getD k.val 0 >>> (i + 1))
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[#[((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
              k.val).rows.getD i (0, 0)).1,
              ((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
              k.val).rows.getD i (0, 0)).2]])
        oP.openingProof = some paths :=
      (restorePaths_friHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _).trans
        (by
          rw [← Exec.Checks.commitDims_modelParams M.toFieldModel sys.fri shape
            (M.wellFormed sys.fri shape htwo) i, ← hidx_eq, hrowsEq]
          exact hrest_i)
    have hpaths_eq : comPaths.getD i #[] = paths := by
      rw [← hcomArr, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_eq_getElem (by rw [hcomLen, List.length_map, List.length_range]; exact hiP),
        Option.getD_some]
    have hoU : (pproof.withPaths inPaths comPaths).openingProof.commitPhaseOpenings[i]? =
        some (CommitPhaseStep.mk oP.logArity oP.siblingValues paths) := by
      dsimp only [Proof.withPaths]
      rw [Array.getElem?_mapIdx, ho']
      dsimp only [Option.map]
      rw [hpaths_eq]
    have hpathsSz : paths.size = P.queries := by
      have h1 := restorePaths_size hrest_i
      simpa using h1
    have hver_i := hverCom₂ i hiP
    rw [hhash₂] at hver_i
    have hroot_eq : (msgM (i + 1)).commitRoot = root := by
      have hne0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
      have hle : i + 1 ≤ numRounds sys.fri shape := hiP
      rw [hmsgM (i + 1)]
      simp only [view, messages, hne0, ↓reduceIte, hle, Nat.add_sub_cancel]
      have hdig : digestsIn ((.digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then [] else
            [.base (pproof.openingProof.commitPowWitnesses.getD i 0)])) : RawMsg F EF D_dig) =
          [pproof.openingProof.commitPhaseCommits.getD i default] := by
        split_ifs <;> simp [digestsIn]
      rw [hdig]
      simp [Array.getD_eq_getD_getElem?, hroot]
    have hpathsEqU : Array.ofFn
          ((modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).commitPaths i) =
        paths :=
      Exec.Checks.ofFn_commitPaths M.toFieldModel sys.fri shape i hoU hpathsSz
    have hrow_u : ∀ k : Fin P.queries,
        P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
          (modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof)
          (msgM 0) rT βM (idxM k) k i =
        P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
          (modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths #[] #[]).openingProof)
          (msgM 0) rT βM (idxM k) k i := fun k => by
      refine commitRowTensor_congr_bin ?_ ?_ _ _ _ _ _ _
      · funext b t
        simp only [modelProof, queryRows, Proof.withPaths]
        congr 2
        refine Array.ext (by simp) fun j h1 h2 => by simp [Array.getElem_map, Array.getElem_mapIdx]
      · funext j t
        simp only [modelProof, sibling, Proof.withPaths, Array.getElem?_mapIdx]
        cases pproof.openingProof.commitPhaseOpenings[j]? <;> rfl
    have hrowsU_eq :
        (Array.ofFn fun k : Fin P.queries =>
          #[P.encRow #[(P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape
                (pproof.withPaths inPaths comPaths).openingProof)
              (msgM 0) rT βM (idxM k) k i).1,
            (P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape
                (pproof.withPaths inPaths comPaths).openingProof)
              (msgM 0) rT βM (idxM k) k i).2]]) =
        (Array.ofFn fun k : Fin P.queries =>
          #[P.encRow #[(P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape
                (pproof.withPaths #[] #[]).openingProof)
              (msgM 0) rT βM (idxM k) k i).1,
            (P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape
                (pproof.withPaths #[] #[]).openingProof)
              (msgM 0) rT βM (idxM k) k i).2]]) :=
      congrArg Array.ofFn (funext fun k =>
        congrArg (fun p : K × K => #[P.encRow #[p.1, p.2]]) (hrow_u k))
    have hver_i' := verifyOpenings_eq_true_of_eq (hasherOf fFS₂) hroot_eq
      (Exec.Checks.commitDims_modelParams M.toFieldModel sys.fri shape
        (M.wellFormed sys.fri shape htwo) i)
      hidx_eq (hrowsU_eq.trans hrowsEq.symm) hpathsEqU hver_i
    refine ⟨root, oP, hroot, ho', ?_⟩
    have hrows_simp :
        (Array.ofFn (n := sys.fri.numQueries) fun t =>
          #[#[(((Array.ofFn fun k : Fin sys.fri.numQueries =>
              queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch k.val).map
                (·.rows)).getD t.val []).getD i (0, 0) |>.1,
            (((Array.ofFn fun k : Fin sys.fri.numQueries =>
              queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch k.val).map
                (·.rows)).getD t.val []).getD i (0, 0) |>.2]]) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[#[((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
                k.val).rows.getD i (0, 0)).1,
            ((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
                k.val).rows.getD i (0, 0)).2]]) := by
      congr 1; funext t; simp only [Exec.Checks.getD_map_ofFn]
    rw [hrows_simp]
    exact prunedMmcs_of_restore hrest_com
      ((Exec.Checks.verifyOpenings_friHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
        hver_i')
  · exact absurd hci (by simp)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper: if two sponge oracles produce the same length-`k` transcript `t`, their messages and
answers agree up to `k`. -/
private theorem answer_congr_of_fsTranscript_eq
    {fFS₁ fFS₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (next : (j : ℕ) → Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) j →
      RawMsg F EF D_dig)
    {k : ℕ} {t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) k}
    (htl₁ : t = fsTranscriptA fFS₁ next k)
    (htl₂ : t = fsTranscriptA fFS₂ next k) :
    let ms₁ := fun j => next j (fsTranscriptA fFS₁ next j)
    let ms₂ := fun j => next j (fsTranscriptA fFS₂ next j)
    (∀ j < k, ms₁ j = ms₂ j) ∧
    (∀ j < k, Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j =
      Cryptix.CertiFRI.Exec.Transcript.answer fFS₂ ms₂ j) ∧
    (∀ j < k, Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j =
      Cryptix.CertiFRI.Exec.Transcript.answer fFS₂ ms₁ j) := by
  intro ms₁ ms₂
  have hms_eq : ∀ j < k, ms₁ j = ms₂ j := fun j hj => by
    have h1 := getElem?_msgs_fsTranscriptA_S fFS₁ next hj
    have h2 := getElem?_msgs_fsTranscriptA_S fFS₂ next hj
    rw [← htl₁, htl₂] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  have hans_eq : ∀ j < k,
      Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j =
        Cryptix.CertiFRI.Exec.Transcript.answer fFS₂ ms₂ j := fun j hj => by
    have h1 := tAnsAt_chalsOf_fsTranscriptA_S fFS₁ next hj
    have h2 := tAnsAt_chalsOf_fsTranscriptA_S fFS₂ next hj
    rw [← h1, ← htl₁, htl₂, h2]
  refine ⟨hms_eq, hans_eq, fun j hj => ?_⟩
  rw [hans_eq j hj]
  unfold Cryptix.CertiFRI.Exec.Transcript.answer
  rw [hms_eq j hj]
  congr 2
  exact Cryptix.CertiFRI.Exec.Transcript.fsTranscript_congr fFS₂ fun i hi =>
    (hms_eq i (lt_trans hi hj)).symm

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper (shared by binary and multi-arity): `mainChallenges` congruence and round-5 `UAtTensor`
state after observing `claimValues`. -/
private theorem mainChallenges_congr_pinned
    (multiArity : Bool) (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (m0 pm mid : RawMsg F EF D_dig) (pins : Array (Array EF))
    (hshape : Stark.shapeOk sys pproof = true)
    (γ z0 : EF) (s : UStateTensor F EF D_dig)
    (hz0 : z0 = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor
      (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA (spongeToFS s₀ f₁)
          (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j))
      s 3 (.ext γ :: mid) false 0 0)
    (hans_ms1 : ∀ j < 5,
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j =
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₂)
        (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity
      M sys (pproof.withPaths #[] #[]) m0 pm mid pins
    let ms₁ := fun j => next j (fsTranscriptA fFS₁ next j)
    let mc := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) s pproof
    let claims := openingClaimsPinned sys pproof mc.zeta z0 pins
    mc = mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof ∧
    mc.zeta = rep M (Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 4).field ∧
    UAtTensor ms₁
      ((uChallengerTensor fFS₁ M.toFieldModel).observeAll mc.state
        ((claimValues claims).toList.map .ext)) 5 (ms₁ 5) false 0 0 := by
  intro fFS₁ fFS₂ next ms₁ mc claims
  have hlast₁ := tLastField_fsTranscriptA_S fFS₁ next
  have h3 : ms₁ 3 = (.ext γ :: mid) ++ secondMessage pproof := by
    show Observation.ext (rep M (tLastField (fsTranscriptA fFS₁ next 3))) ::
      (mid ++ secondMessage (pproof.withPaths #[] #[])) = _
    rw [hlast₁ 2, hγ]; rfl
  have h4 : ms₁ 4 = [.digest pproof.quotientCommit] := rfl
  have ha3 : UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll s (secondMessage pproof))
      3 (ms₁ 3) false 0 0 := by
    rw [h3]; exact hs.observeAll fFS₁ M.toFieldModel (secondMessage pproof)
  have hα_eq : (uChallengerTensor fFS₁ M.toFieldModel).sampleExt
      ((uChallengerTensor fFS₁ M.toFieldModel).observeAll s (secondMessage pproof)) =
      (uChallengerTensor fFS₂ M.toFieldModel).sampleExt
      ((uChallengerTensor fFS₂ M.toFieldModel).observeAll s (secondMessage pproof)) :=
    uChallengerTensor_sampleExt_congr M.toFieldModel ha3 (hans_ms1 3 (by omega))
  have ha4 : UAtTensor ms₁
      ((uChallengerTensor fFS₁ M.toFieldModel).observe
        ((uChallengerTensor fFS₁ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₁ M.toFieldModel).observeAll s (secondMessage pproof))).2
        (.digest pproof.quotientCommit)) 4 (ms₁ 4) false 0 0 := by
    rw [h4]
    exact (ha3.sampleExt_zero fFS₁ M.toFieldModel).2.observe_next fFS₁ M.toFieldModel _
  have hζ_eq : (uChallengerTensor fFS₁ M.toFieldModel).sampleExt
      ((uChallengerTensor fFS₁ M.toFieldModel).observe
        ((uChallengerTensor fFS₁ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₁ M.toFieldModel).observeAll s (secondMessage pproof))).2
        (.digest pproof.quotientCommit)) =
      (uChallengerTensor fFS₂ M.toFieldModel).sampleExt
      ((uChallengerTensor fFS₂ M.toFieldModel).observe
        ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll s (secondMessage pproof))).2
        (.digest pproof.quotientCommit)) := by
    have h1 := uChallengerTensor_sampleExt_congr M.toFieldModel ha4 (hans_ms1 4 (by omega))
    change _ = (uChallengerTensor fFS₂ M.toFieldModel).sampleExt
      ((uChallengerTensor fFS₁ M.toFieldModel).observe
        ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll s (secondMessage pproof))).2
        (.digest pproof.quotientCommit))
    rw [← hα_eq]
    exact h1
  have hmc_eq : mc = mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof := by
    unfold mc mainChallenges
    dsimp only
    rw [hζ_eq, hα_eq]
  have hζ_val : mc.zeta = rep M (Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 4).field :=
    (ha4.sampleExt_zero fFS₁ M.toFieldModel).1
  have ha4_st : UAtTensor ms₁ mc.state 4 (ms₁ 4) true 1 0 :=
    (ha4.sampleExt_zero fFS₁ M.toFieldModel).2
  have h5_msg : ms₁ 5 = (claimValues claims).toList.map .ext := by
    show List.map Observation.ext (claimValues (openingClaimsPinned sys (pproof.withPaths #[] #[])
      (rep M (tLastField (fsTranscriptA fFS₁ next 5)))
      (rep M (tFieldAt (chalsOf (fsTranscriptA fFS₁ next 5)) 0)) pins)).toList = _
    have hz5 : rep M (tFieldAt (chalsOf (fsTranscriptA fFS₁ next 5)) 0) = z0 := by
      rw [hz0]; show rep M (tAnsAt _ 0).field = _
      rw [tAnsAt_chalsOf_fsTranscriptA_S fFS₁ next (show 0 < 5 by omega)]; rfl
    rw [hlast₁ 4, ← hζ_val, hz5]; rfl
  have hne := claimValues_openingClaimsPinned_ne_nil sys pproof hshape
    (M.degree_eq ▸ M.extData.d_pos) mc.zeta z0 pins
  refine ⟨hmc_eq, hζ_val, ?_⟩
  rw [h5_msg]
  exact ha4_st.observeAll_next fFS₁ M.toFieldModel (fun h => hne (List.map_eq_nil_iff.mp h))

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper: construct `AgreesTensor` from `transcriptFromTensor` and transcript answers (binary). -/
private theorem agreesTensor_of_transcript_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (f₁ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (st : UStateTensor F EF D_dig) (ms₁ : ℕ → RawMsg F EF D_dig) :
    let fFS₁ := spongeToFS s₀ f₁
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let ch := transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri shape
      (claimValues claims) pproof.openingProof
    let msgM : ℕ → Compiled.Msg K D_dig shape.length :=
      fun j => view M.toFieldModel sys.fri shape
        (messages sys.fri shape (claims.map (·.commitment)) (claimPoints claims)
          (claimValues claims) pproof.openingProof j)
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2))),
      UAtTensor ms₁
        ((uChallengerTensor fFS₁ M.toFieldModel).observeAll st
          ((claimValues claims).toList.map .ext)) 5 (ms₁ 5) false 0 0 →
      0 < tensorNumChallenges W + tensorNumChallenges Mopen →
      (∀ i < numRounds sys.fri shape,
        ms₁ (5 + 1 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)])) →
      ms₁ (5 + 1 + numRounds sys.fri shape) =
        finalMessage (numRounds sys.fri shape) pproof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) →
      pproof.openingProof.finalPoly.size ≠ 0 →
      (∀ j < 5 + (P.rounds + 2), tAnsAt (chalsOf t) j = Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j) →
      AgreesTensor M.toFieldModel sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) (pproof.withPaths #[] #[]).openingProof
        ch msgM
        (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5))
        (fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
        (fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) := by
  intro fFS₁ shape P W Mopen claims ch msgM t ha5 hpos hmC hmF hfinal hans_t
  obtain ⟨hcol, hopen, hcolW, hopenW, hβ, _, hidx⟩ :=
    transcriptTailTensor_ufreeTensor fFS₁ M.toFieldModel sys.fri shape pproof.openingProof
      5 ha5 hpos hmC hmF hfinal
  change ch.schedule.colChallenges = _ at hcol
  change ch.schedule.openChallenges = _ at hopen
  change ch.betas = _ at hβ
  change ch.indices = _ at hidx
  have hcolSz : ch.schedule.colChallenges.size = tensorNumChallenges W := by
    rw [hcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch.schedule.openChallenges.size = tensorNumChallenges Mopen := by
    rw [hopen, List.size_toArray, List.length_map, List.length_range]
  refine
    { msg := fun _ _ => rfl
      colSize := hcolSz
      openSize := hopenSz
      colWeights := hcolW
      openWeights := hopenW
      colChals := fun b => ?_
      openChals := fun b => ?_
      beta := fun i hi => ?_
      index := fun k => ?_ }
  · dsimp only [tensorChalOfAns]
    rw [hans_t 5 (by omega)]
    have hlt : b.val < ch.schedule.colChallenges.size := by rw [hcolSz]; exact b.isLt
    have hg : ch.schedule.colChallenges[b.val]'hlt =
        Function.surjInv M.surj ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt b.val) := by
      have := Cryptix.CertiFRI.Exec.Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt k))
        (tensorNumChallenges W) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← hcol, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · dsimp only [tensorChalOfAns]
    rw [hans_t 5 (by omega)]
    have hlt : b.val < ch.schedule.openChallenges.size := by rw [hopenSz]; exact b.isLt
    have hg : ch.schedule.openChallenges[b.val]'hlt =
        Function.surjInv M.surj
          ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt (tensorNumChallenges W + b.val)) := by
      have := Cryptix.CertiFRI.Exec.Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj
          ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt (tensorNumChallenges W + k)))
        (tensorNumChallenges Mopen) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← hopen, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · have hi' : i < P.rounds := hi
    rw [ite_eq_left hi', tFieldAt, hans_t (6 + i) (by omega), hβ,
      Cryptix.CertiFRI.Exec.Transcript.getD_map_range, ite_eq_left hi, Function.surjInv_eq M.surj]
  · rw [hans_t (6 + P.rounds) (by omega), hidx, Cryptix.CertiFRI.Exec.Transcript.getD_map_range,
      ite_eq_left k.isLt]
    rfl

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: lift unpruned binary `verifyClaimsFromTensor` acceptance on `f₁` to compiled
`P.verifyWithTensor` acceptance on `projHashFun f₁`. -/
private theorem verRun_of_unprune_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (f₁ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (st : UStateTensor F EF D_dig)
    (inPaths comPaths : Array (Array (List D_dig))) :
    let fFS₁ := spongeToFS s₀ f₁
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let ch := transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri shape
      (claimValues claims) pproof.openingProof
    let msgM : ℕ → Compiled.Msg K D_dig shape.length :=
      fun j => view M.toFieldModel sys.fri shape
        (messages sys.fri shape (claims.map (·.commitment)) (claimPoints claims)
          (claimValues claims) pproof.openingProof j)
    ∀ (rT : TensorChal K W Mopen) (βM : ℕ → K) (idxM : Fin P.queries → ℕ),
      claimShape claims = shape →
      Fri.shapeOk (F := F) sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensor M.toFieldModel sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) (pproof.withPaths #[] #[]).openingProof
        ch msgM rT βM idxM →
      verifyClaimsFromTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁)))
        (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri claims
        (pproof.withPaths inPaths comPaths).openingProof = true →
      (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen
        (tensorCoord sys.fri shape)
        (modelProof M.toFieldModel sys.fri shape (pproof.withPaths inPaths comPaths).openingProof)
        msgM rT βM idxM).run (Cryptix.CertiFRI.Sponge.projHashFun f₁) = true := by
  intro fFS₁ shape P W Mopen claims ch msgM rT βM idxM hsh hfs hag0 hvUnp₁
  simp only [verifyClaimsFromTensor, verifyFromTensor, Bool.and_eq_true] at hvUnp₁
  have hvtUnp₁ : verifyWithTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof ch = true := by
    have haux : ∀ sh, sh = shape →
        verifyWithTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri sh
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          (pproof.withPaths inPaths comPaths).openingProof
          (transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri sh
            (claimValues claims) (pproof.withPaths inPaths comPaths).openingProof) = true →
        verifyWithTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          (pproof.withPaths inPaths comPaths).openingProof ch = true := by
      rintro _ rfl h; exact h
    exact haux (claimShape claims) hsh hvUnp₁.2.2
  have hfsU : Fri.shapeOk (F := F) sys.fri shape (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof = true := by
    rw [withPaths_friShapeOk]; exact hfs
  have hagU : AgreesTensor M.toFieldModel sys.fri shape (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof ch msgM rT βM idxM :=
    { msg := fun j _ => congrArg (view M.toFieldModel sys.fri shape) (by cases j <;> rfl)
      colSize := hag0.colSize
      openSize := hag0.openSize
      colWeights := hag0.colWeights
      openWeights := hag0.openWeights
      colChals := hag0.colChals
      openChals := hag0.openChals
      beta := hag0.beta
      index := hag0.index }
  obtain ⟨_, hmc⟩ := modelChecksTensor_of_verifyWithTensor M.toFieldModel sys.fri shape
    (M.wellFormed sys.fri shape htwo) (hasherOf fFS₁) hfsU hagU hvtUnp₁
  exact (P.run_verifyWithTensor W Mopen (tensorCoord sys.fri shape)
    (Cryptix.CertiFRI.Sponge.projHashFun f₁) _ _ _ _ _).trans hmc

omit [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `verifyWithTensor` across two pruned MMCS hasher pairs. -/
private theorem verifyWithTensor_transfer
    (inH₁ inH₂ : MerkleHasher F D_dig) (friH₁ friH₂ : MerkleHasher EF D_dig)
    (params : FriParams) (shape : ClaimShape) (commitments : Array D_dig)
    (points values : Array EF)
    (proof : FriProof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (ch : TensorChallenges EF)
    (hvt₁ : verifyWithTensor (prunedMmcs inH₁) (prunedMmcs friH₁) params shape commitments
      points values proof ch = true)
    (hin : inputChecks (prunedMmcs inH₁) params shape commitments proof.inputOpenings ch.indices =
      true →
      inputChecks (prunedMmcs inH₂) params shape commitments proof.inputOpenings ch.indices = true)
    (hcom : (∀ k : Fin params.numQueries,
        (queryResultTensor (F := F) params shape points values proof ch k.val).ok = true) →
      commitChecks (prunedMmcs friH₁) params.numQueries (logMaxHeight params.logBlowup shape)
        (numRounds params shape) proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensor (F := F) params shape points values proof ch k.val).map (·.rows)) = true →
      commitChecks (prunedMmcs friH₂) params.numQueries (logMaxHeight params.logBlowup shape)
        (numRounds params shape) proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensor (F := F) params shape points values proof ch k.val).map (·.rows)) = true) :
    verifyWithTensor (prunedMmcs inH₂) (prunedMmcs friH₂) params shape commitments points values
      proof ch = true := by
  have hsplit : (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun k =>
        decide (ch.indices.getD k 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks (prunedMmcs inH₁) params shape commitments proof.inputOpenings ch.indices
      && (Array.ofFn fun k : Fin params.numQueries =>
        queryResultTensor (F := F) params shape points values proof ch k.val).all (·.ok)
      && commitChecks (prunedMmcs friH₁) params.numQueries (logMaxHeight params.logBlowup shape)
        (numRounds params shape) proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensor (F := F) params shape points values proof ch k.val).map (·.rows))) =
      true := hvt₁
  simp only [Bool.and_eq_true] at hsplit
  obtain ⟨⟨⟨⟨⟨hpowB, hidxSzB⟩, hidxLtB⟩, hin₁⟩, hqOk⟩, hcom₁⟩ := hsplit
  have hok_all : ∀ k : Fin params.numQueries,
      (queryResultTensor (F := F) params shape points values proof ch k.val).ok = true := fun k => by
    have h := Array.all_eq_true.mp hqOk k.val (by rw [Array.size_ofFn]; exact k.isLt)
    rwa [Array.getElem_ofFn] at h
  show (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun k =>
        decide (ch.indices.getD k 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks (prunedMmcs inH₂) params shape commitments proof.inputOpenings ch.indices
      && (Array.ofFn fun k : Fin params.numQueries =>
        queryResultTensor (F := F) params shape points values proof ch k.val).all (·.ok)
      && commitChecks (prunedMmcs friH₂) params.numQueries (logMaxHeight params.logBlowup shape)
        (numRounds params shape) proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensor (F := F) params shape points values proof ch k.val).map (·.rows))) =
      true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hpowB, hidxSzB⟩, hidxLtB⟩, hin hin₁⟩, hqOk⟩, hcom hok_all hcom₁⟩

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract the per-round commit-path restoration list from `restorePinnedPathsHashM`. -/
private theorem restorePinnedPathsHashM_com
    (M : StarkModel F EF K) (sys : System F D_dig)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width)
      (5 + ((modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2)))
    (ζ z0 : EF) (hζ_t : rep M (tFieldAt (chalsOf t) 4) = ζ)
    (hz0_t : rep M (tFieldAt (chalsOf t) 0) = z0)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x)
    (inPaths comPaths : Array (Array (List D_dig)))
    (h : (restorePinnedPathsHashM M sys pproof pins htwo t).run g = some (inPaths, comPaths)) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
    let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
    let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
    ∃ comL, comL.toArray = comPaths ∧
      (comRestoreListBin M sys shape pproof htwo (pinnedMsgBin M sys pproof ζ z0 pins 0) rT βM
        idxM g).mapM id = some comL := by
  subst hζ_t; subst hz0_t
  rw [restorePinnedPathsHashM, run_bind, run_bind] at h
  split at h
  · next _ comL _ hcomM =>
    rw [run_pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [run_mapM_oc] at hcomM
    exact ⟨comL, h.2, hcomM⟩
  · rw [run_pure] at h
    exact absurd h (by simp)

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer binary `inputChecks` from `f₁` to `f₂` via `restorePinnedPathsHashM` and
`P.verifyWithTensor`. -/
private theorem restore_hin_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgBin M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      (∀ k, idxM k = ch.indices.getD k.val 0) →
      inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        sys.fri shape (claims.map (·.commitment)) pproof.openingProof.inputOpenings ch.indices =
          true →
      (restorePinnedPathsHashM M sys pproof pins htwo t).run (Cryptix.CertiFRI.Sponge.projHashFun f₂) =
        some (inPaths, comPaths) →
      verBinRun M sys shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        sys.fri shape (claims.map (·.commitment)) pproof.openingProof.inputOpenings ch.indices =
          true := by
  intro shape P W Mopen claims msgM t inPaths comPaths rT βM idxM
    hidxM hinPruned₁ hrestRun₂ hverRun₂
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf (spongeToFS s₀ f₂) :=
    (hasherOf_spongeToFS s₀ f₂).symm
  rw [restorePinnedPathsHashM, run_bind, run_bind] at hrestRun₂
  split at hrestRun₂
  · next inL _ hinM _ =>
    rw [run_pure, Option.some.injEq, Prod.mk.injEq] at hrestRun₂
    rw [run_mapM_oc] at hinM
    unfold verBinRun at hverRun₂
    have hverIn₂ := verifyWithTensor_bin_input_of_run hverRun₂
    exact inputChecks_congr_bin s₀ M sys pproof pins htwo ζ z0 ch inPaths comPaths inL idxM msgM
      rfl hidxM hinPruned₁ hrestRun₂.1 hinM (fun b => by rw [← hhash₂]; exact hverIn₂ b)
  · rw [run_pure] at hrestRun₂
    exact absurd hrestRun₂ (by simp)

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer binary `commitChecks` from `f₁` to `f₂` via `restorePinnedPathsHashM` and
`P.verifyWithTensor`. -/
private theorem restore_hcom_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgBin M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      rep M (tFieldAt (chalsOf t) 4) = ζ →
      rep M (tFieldAt (chalsOf t) 0) = z0 →
      Fri.shapeOk (F := F) sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensor M.toFieldModel sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims)
        (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM →
      (∀ k : Fin sys.fri.numQueries,
        (queryResultTensor (F := F) sys.fri shape (claimPoints claims) (claimValues claims)
          pproof.openingProof ch k.val).ok = true) →
      commitChecks (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (numRounds sys.fri shape)
        pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin sys.fri.numQueries =>
          queryResultTensor (F := F) sys.fri shape (claimPoints claims) (claimValues claims)
            pproof.openingProof ch k.val).map (·.rows)) = true →
      (restorePinnedPathsHashM M sys pproof pins htwo t).run (Cryptix.CertiFRI.Sponge.projHashFun f₂) =
        some (inPaths, comPaths) →
      verBinRun M sys shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      commitChecks (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (numRounds sys.fri shape)
        pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin sys.fri.numQueries =>
          queryResultTensor (F := F) sys.fri shape (claimPoints claims) (claimValues claims)
            pproof.openingProof ch k.val).map (·.rows)) = true := by
  intro shape P W Mopen claims msgM t inPaths comPaths rT βM idxM
    hζ_t hz0_t hfs hag0 hok hcomPruned₁ hrestRun₂ hverRun₂
  obtain ⟨comL, hcomArr, hcomM⟩ := restorePinnedPathsHashM_com M sys pproof pins htwo t ζ z0
    hζ_t hz0_t (Cryptix.CertiFRI.Sponge.projHashFun f₂) inPaths comPaths hrestRun₂
  have f0 := commitChecks_congr_bin s₀ M sys shape (f₁ := f₁) (f₂ := f₂) pproof htwo
    (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) ch inPaths comPaths comL
    rT βM idxM msgM
  have f1 := f0 (fun _ => rfl) hfs hag0
    (fun k => by rw [withPaths_queryResultTensor]; exact hok k)
  exact f1 hcomPruned₁ hcomArr hcomM hverRun₂

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer binary `verifyWithTensor` from `f₁` to `f₂` given matching restored paths and
compiled verifier acceptance on `f₂`. -/
private theorem verifyWithTensor_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgBin M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      rep M (tFieldAt (chalsOf t) 4) = ζ →
      rep M (tFieldAt (chalsOf t) 0) = z0 →
      Fri.shapeOk (F := F) sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensor M.toFieldModel sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims)
        (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM →
      verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁)))) sys.fri shape
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        pproof.openingProof ch = true →
      (restorePinnedPathsHashM M sys pproof pins htwo t).run (Cryptix.CertiFRI.Sponge.projHashFun f₂) =
        some (inPaths, comPaths) →
      verBinRun M sys shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂)))) sys.fri shape
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        pproof.openingProof ch = true :=
  fun t inPaths comPaths hζ_t hz0_t hfs hag0 hvt₁ hrestRun₂ hverRun₂ =>
    verifyWithTensor_transfer _ _ _ _ sys.fri _ _ _ _ _ ch hvt₁
      (fun hin₁ => restore_hin_congr_bin s₀ M sys pproof pins htwo ζ z0 ch t inPaths comPaths
        (fun k => hag0.index k) hin₁ hrestRun₂ hverRun₂)
      (fun hok hcom₁ => restore_hcom_congr_bin s₀ M sys pproof pins htwo ζ z0 ch t inPaths comPaths
        hζ_t hz0_t hfs hag0 hok hcom₁ hrestRun₂ hverRun₂)

/-- Helper: binary-arity `checkAfterChallengesPinned` congruence from `shardCompPinnedBinSponge`
outcome. -/
private theorem checkAfterChallengesPinned_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (hfixed : sys.FixedOk)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (m0 pm mid : RawMsg F EF D_dig) (pins : Array (Array EF))
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hpm : digestsIn pm = [])
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D_dig K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompPinnedBinSponge s₀ M sys B pproof m0 pm mid pins) l₀ b l₁)
    (hf₁ : ∀ x y, l₁.dlookup x = some y → f₁ x = y)
    (hf₂ : ∀ x y, l₁.dlookup x = some y → f₂ x = y)
    (hshape : Stark.shapeOk sys pproof = true)
    (hpins : shardPinsOk sys pproof.active pins = true)
    (β γ acc z0 : EF) (s : UStateTensor F EF D_dig)
    (hz0 : z0 = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor
      (fun j => nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA (spongeToFS s₀ f₁)
          (nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j))
      s 3 (.ext γ :: mid) false 0 0)
    (hcheck₁ : checkAfterChallengesPinned false
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      (uChallengerTensor (spongeToFS s₀ f₁) M.toFieldModel) sys pproof s β γ acc z0 pins = true) :
    (∀ j < 5,
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j =
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₂)
        (fun j => nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₂)
            (nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j) ∧
    checkAfterChallengesPinned false
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      (uChallengerTensor (spongeToFS s₀ f₂) M.toFieldModel) sys pproof s β γ acc z0 pins = true := by
  set fFS₁ := spongeToFS s₀ f₁
  set fFS₂ := spongeToFS s₀ f₂
  set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) false
    M sys (pproof.withPaths #[] #[]) m0 pm mid pins
  set ms₁ := fun j => next j (fsTranscriptA fFS₁ next j)
  obtain ⟨htwo, inPaths, comPaths, hrestRun₁, hcheckUnp₁⟩ :=
    unprune_checkPinned M sys hfixed fFS₁ pproof m0 pm mid pins hshape hpins β γ acc z0 s hz0 hγ hs
      hcheck₁
  set shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  set P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  set W := maxWidth shape
  set Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  set rMax := pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (pinnedSpongeDigCap B) (5 + (P.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  unfold shardCompPinnedBinSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f₁ hder hf₁
      (fun j _ => digestsIn_nextMsgPinned_le false M sys B _ m0 pm mid pins hm0 hpm hmid j _))
      False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hf₁' : ∀ x y, l'.dlookup x = some y → f₁ x = y :=
      fun x y h => hf₁ x y (dlookup_of_prefix h (hrestOut.prefix.trans hver.prefix))
    have hf₂' : ∀ x y, l'.dlookup x = some y → f₂ x = y :=
      fun x y h => hf₂ x y (dlookup_of_prefix h (hrestOut.prefix.trans hver.prefix))
    have hf₁'' : ∀ x y, l''.dlookup x = some y → f₁ x = y :=
      fun x y h => hf₁ x y (dlookup_of_prefix h hver.prefix)
    have hf₂'' : ∀ x y, l''.dlookup x = some y → f₂ x = y :=
      fun x y h => hf₂ x y (dlookup_of_prefix h hver.prefix)
    obtain ⟨_, _, htl₁, _, _⟩ := outcome_deriveSpongeA (l_fin := l₁) (r := rMax) f₁ hder hf₁' hr_le
    obtain ⟨_, _, htl₂, _, _⟩ := outcome_deriveSpongeA (l_fin := l₁) (r := rMax) f₂ hder hf₂' hr_le
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hf₁''
      rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge, htl₁, hrestRun₁ _ (hasherOf_spongeToFS s₀ f₁).symm] at h1
      exact h1.symm
    subst hoptEq
    dsimp only at hver
    obtain ⟨_, hans_eq, hans_ms1⟩ := answer_congr_of_fsTranscript_eq next htl₁ htl₂
    refine ⟨fun j hj => hans_eq j (by omega), ?_⟩
    obtain ⟨hmc_eq, hζ_val, ha5⟩ := mainChallenges_congr_pinned false s₀ M sys pproof m0 pm mid
      pins hshape γ z0 s hz0 hγ hs (fun j hj => hans_ms1 j (by omega))
    simp only [checkAfterChallengesPinned, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte]
      at hcheck₁ hcheckUnp₁ ⊢
    change (((zetaOk pproof (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta = true ∧
          pinningPointOk sys.fri.logBlowup pproof z0 = true) ∧
        tensorCapOk sys.fri (claimShape (openingClaimsPinned sys pproof
          (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta z0 pins)) = true) ∧
      verifyClaimsFromTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
        (uChallengerTensor fFS₂ M.toFieldModel)
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).state sys.fri
        (openingClaimsPinned sys pproof
          (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta z0 pins)
        pproof.openingProof = true) ∧
      constraintsOk sys pproof β γ acc
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).alpha
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta = true
    rw [← hmc_eq]
    set mc := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) s pproof
    set claims := openingClaimsPinned sys pproof mc.zeta z0 pins
    obtain ⟨⟨⟨⟨hzetaOk, hpinOk⟩, hcapOk⟩, hv₁⟩, hconstr⟩ := hcheck₁
    refine ⟨⟨⟨⟨hzetaOk, hpinOk⟩, hcapOk⟩, ?_⟩, hconstr⟩
    have hsh : claimShape claims = shape := by
      rw [claimShape_openingClaimsPinned sys pproof hshape hfixed mc.zeta z0 pins hpins,
        ← M.degree_eq]
    have hact_ne : ¬ (activeIndices pproof.active).isEmpty := by
      have h := hshape
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
    have hpos : 0 < tensorNumChallenges W + tensorNumChallenges Mopen :=
      pos_tensorChallenges_starkShapePinned sys M.extData.d hact_ne pproof.logDegrees
    simp only [verifyClaimsFromTensor, verifyFromTensor, Bool.and_eq_true] at hv₁ ⊢
    obtain ⟨hwu, hfs_c, hvt₁⟩ := hv₁
    refine ⟨hwu, hfs_c, ?_⟩
    have hfs : Fri.shapeOk (F := F) sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true :=
      hsh ▸ (hfs_c : Fri.shapeOk (F := F) sys.fri (claimShape claims) (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true)
    have hfinal : pproof.openingProof.finalPoly.size ≠ 0 := by
      have h := hfs
      simp only [Fri.shapeOk, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.2]
      exact (Nat.two_pow_pos _).ne'
    have hmC : ∀ i < numRounds sys.fri shape,
        ms₁ (5 + 1 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)]) := fun i hi => by
      rw [show 5 + 1 + i = i + 6 by omega]
      show messages sys.fri shape #[] #[] #[] (pproof.withPaths #[] #[]).openingProof (i + 1) = _
      rw [messages, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi),
        Nat.add_sub_cancel]
      rfl
    have hmF : ms₁ (5 + 1 + numRounds sys.fri shape) =
        finalMessage (numRounds sys.fri shape) pproof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) := by
      rw [show 5 + 1 + numRounds sys.fri shape = numRounds sys.fri shape + 6 by omega]
      show messages sys.fri shape #[] #[] #[] (pproof.withPaths #[] #[]).openingProof
        (numRounds sys.fri shape + 1) = _
      rw [messages, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)]
      rfl
    have hPr : P.rounds = numRounds sys.fri shape := rfl
    have htail_eq :
        transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
          (claimValues claims) pproof.openingProof =
        transcriptFromTensor (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri shape
          (claimValues claims) pproof.openingProof :=
      uChallengerTensor_transcriptTail_congr M.toFieldModel sys.fri shape pproof.openingProof
        5 ha5 hpos hmC hmF hfinal (fun j hj => hans_ms1 (5 + j) (by rw [hPr]; omega))
    have hans_t : ∀ j < 5 + (P.rounds + 2), tAnsAt (chalsOf t) j =
        Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j := fun j hj => by
      rw [htl₁]; exact tAnsAt_chalsOf_fsTranscriptA_S fFS₁ next hj
    have hag0 := agreesTensor_of_transcript_bin s₀ M sys f₁ pproof pins htwo mc.zeta z0 mc.state
      ms₁ t ha5 hpos hmC hmF hfinal hans_t
    have hζ_t : rep M (tFieldAt (chalsOf t) 4) = mc.zeta := by
      show rep M (tAnsAt (chalsOf t) 4).field = _
      rw [hans_t 4 (by omega), hζ_val]
    have hz0_t : rep M (tFieldAt (chalsOf t) 0) = z0 := by
      show rep M (tAnsAt (chalsOf t) 0).field = _
      rw [hans_t 0 (by omega), hz0]; rfl
    have hrestRun₂ : (restorePinnedPathsHashM M sys pproof pins htwo t).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = some (inPaths, comPaths) := by
      have h := hrestOut.run_eq hf₂''
      rwa [Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at h
    have hverRun₁ := verRun_of_unprune_bin s₀ M sys f₁ pproof pins htwo mc.zeta z0 mc.state
      inPaths comPaths _ _ _ hsh hfs hag0 hcheckUnp₁.1.2
    have hverRun₂ :
        verBinRun M sys shape pproof htwo inPaths comPaths
          (pinnedMsgBin M sys pproof mc.zeta z0 pins)
          (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5))
          (fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
          (fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)
          (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true := by
      unfold verBinRun pinnedMsgBin
      have h1 := hver.run_eq hf₁
      have h2 := hver.run_eq hf₂
      rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at h1 h2
      have hmsg_eq : (fun j => view M.toFieldModel sys.fri shape
          (messages sys.fri shape
            ((openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins).map
              (·.commitment))
            (claimPoints (openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins))
            (claimValues (openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins))
            (pproof.withPaths inPaths comPaths).openingProof j)) =
          (fun j => view M.toFieldModel sys.fri shape
            (messages sys.fri shape (claims.map (·.commitment)) (claimPoints claims)
              (claimValues claims) pproof.openingProof j)) := by
        funext j; rw [hζ_t, hz0_t]; rfl
      rw [hmsg_eq] at h1 h2
      have hb : b = true := Eq.trans h1.symm hverRun₁
      exact Eq.trans h2 hb
    have hvt₁' : verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
        (transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
          (claimValues claims) pproof.openingProof) = true := by
      exact (show ∀ sh, sh = shape →
          verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
            (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri sh
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
            (transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri sh
              (claimValues claims) pproof.openingProof) = true →
          verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
            (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
            (transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
              (claimValues claims) pproof.openingProof) = true by
        rintro _ rfl h; exact h) (claimShape claims) hsh hvt₁
    have hvt₂ := verifyWithTensor_congr_bin s₀ M sys pproof pins htwo mc.zeta z0 _ t
      inPaths comPaths hζ_t hz0_t hfs hag0 hvt₁' hrestRun₂ hverRun₂
    suffices ∀ (sh : ClaimShape), sh = shape →
        verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
          (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) sys.fri sh
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
          (transcriptFromTensor (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri sh
            (claimValues claims) pproof.openingProof) = true from
      this (claimShape claims) hsh
    rintro sh rfl
    rw [← htail_eq]
    exact hvt₂

omit [Field K] [DecidableEq K] [DecidableEq D_dig] [Inhabited D_dig]
  [DecidableEq F] [DecidableEq EF] in
private lemma withPaths_queryResultTensorMulti' (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ) (points values : Array EF)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (inPaths comPaths : Array (Array (List D_dig))) (ch : TensorChallenges EF) (t : ℕ) :
    queryResultTensorMulti (F := F) params shape arities points values
        (pproof.withPaths inPaths comPaths).openingProof ch t =
      queryResultTensorMulti (F := F) params shape arities points values
        pproof.openingProof ch t := by
  have hqr : Fri.queryRows (pproof.withPaths inPaths comPaths).openingProof t =
      Fri.queryRows pproof.openingProof t := by
    unfold Fri.queryRows
    simp only [Proof.withPaths]
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp [Array.getElem_map, Array.getElem_mapIdx]
  have hsib : (fun i => Fri.siblingsMulti (pproof.withPaths inPaths comPaths).openingProof i t) =
      (fun i => Fri.siblingsMulti pproof.openingProof i t) := by
    funext i
    unfold Fri.siblingsMulti
    simp only [Proof.withPaths, Array.getElem?_mapIdx]
    cases pproof.openingProof.commitPhaseOpenings[i]? <;> rfl
  unfold queryResultTensorMulti Fri.checkQueryTensorMulti
  rw [hqr, hsib]
  rfl

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `inputChecks` under multi-arity `modelParamsMulti` from `f₁` to `f₂`. -/
private theorem inputChecks_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF)
    (inPaths comPaths : Array (Array (List D_dig)))
    (inL : List (Array (List D_dig)))
    (idxM : Fin (modelParamsMulti M.toFieldModel sys.fri
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
      (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
      (scheduleOfShape_sum_le hcap)).queries → ℕ)
    (msgM : ℕ → Compiled.Msg K D_dig
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length)
    (hmsg0 : msgM 0 = viewMulti M.toFieldModel sys.fri
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
      (messagesMulti sys.fri
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
        (claimPoints (openingClaimsPinned sys pproof ζ z0 pins))
        (claimValues (openingClaimsPinned sys pproof ζ z0 pins)) pproof.openingProof 0))
    (hidxM : ∀ k, idxM k = ch.indices.getD k.val 0)
    (hinPruned₁ : inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
      pproof.openingProof.inputOpenings ch.indices = true)
    (hinArr : inL.toArray = inPaths)
    (hinM : (List.map (fun b : Fin (modelParamsMulti M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).batches =>
      (restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
        ((modelParamsMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).dims b)
        (Array.ofFn fun k => idxM k >>>
          ((modelParamsMulti M.toFieldModel sys.fri
            (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
            (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).n -
            Merkle.maxLogHeight ((modelParamsMulti M.toFieldModel sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
              (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
              (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
              (scheduleOfShape_sum_le hcap)).dims b).toList))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths #[] #[]).openingProof).inputRows b))
        (match pproof.openingProof.inputOpenings[b.val]? with
          | some o => o.openingProof | none => ⟨#[]⟩)).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂))
      (List.finRange _)).mapM id = some inL)
    (hverIn₂ : ∀ b : Fin (modelParamsMulti M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).batches,
      Merkle.verifyOpenings (hasherOf (spongeToFS s₀ f₂)) ((msgM 0).inputRoots b)
        ((modelParamsMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).dims b)
        (Array.ofFn fun k => idxM k >>>
          ((modelParamsMulti M.toFieldModel sys.fri
            (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
            (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).n -
            Merkle.maxLogHeight ((modelParamsMulti M.toFieldModel sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
              (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
              (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
              (scheduleOfShape_sum_le hcap)).dims b).toList))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths inPaths comPaths).openingProof).inputRows b))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths inPaths comPaths).openingProof).inputPaths b)) = true) :
    inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
      pproof.openingProof.inputOpenings ch.indices = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let claims := openingClaimsPinned sys pproof ζ z0 pins
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf fFS₂ := (hasherOf_spongeToFS s₀ f₂).symm
  obtain ⟨hinLen, hinGet⟩ := getElem_of_mapM_id_eq_some hinM
  refine Exec.CompletenessChecks.inputChecks_of_open
    (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂))) fun b hb => ?_
  have hbP : b < P.batches := hb
  simp only [Fri.inputChecks, List.all_eq_true, List.mem_range] at hinPruned₁
  have hb1 := hinPruned₁ b hb
  split at hb1
  · next root o hroot ho =>
    obtain ⟨_, _, hver1⟩ := prunedMmcs_accepts hb1
    obtain ⟨hrowsSz, _⟩ := Exec.Checks.size_of_verifyOpenings hver1
    rw [Array.size_ofFn] at hrowsSz
    have ho' : pproof.openingProof.inputOpenings[b]? = some (o : BatchOpening F (PrunedPaths D_dig)) := ho
    have ho0 : (pproof.withPaths #[] #[]).openingProof.inputOpenings[b]? =
        some { openedValues := o.openedValues, openingProof := #[] } := by
      dsimp only [Proof.withPaths]; rw [Array.getElem?_mapIdx, ho']; rfl
    have hrowsEq : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths #[] #[]).openingProof).inputRows ⟨b, hbP⟩) =
        o.openedValues.map fun r => r.map fun row => row.map M.base.toModel := by
      refine Array.ext (by simp [hrowsSz]) fun t h1 h2 => ?_
      simp only [Array.getElem_ofFn, Array.getElem_map, modelProofMulti, queryRows]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, ho0, Option.map_some,
        Option.getD_some, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by simpa [hrowsSz] using h1), Option.getD_some]
    have hidx_eq : (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList)) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>>
            (logMaxHeight sys.fri.logBlowup shape -
              Merkle.maxLogHeight (batchDims sys.fri.logBlowup (shape.getD b [])).toList)) := by
      congr 1; funext k; rw [hidxM k]; rfl
    have hrest_b := hinGet b
      (by rw [List.length_map, List.length_finRange]; exact hbP)
      (by rw [hinLen, List.length_map, List.length_finRange]; exact hbP)
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, run_restorePathsM,
      hhash₂, ho'] at hrest_b
    let paths := inL[b]'(by rw [hinLen, List.length_map, List.length_finRange]; exact hbP)
    have hrest_in : restorePaths (inputHasher M.toFieldModel (hasherOf fFS₂))
        (batchDims sys.fri.logBlowup (shape.getD b []))
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>>
            (logMaxHeight sys.fri.logBlowup shape -
              Merkle.maxLogHeight (batchDims sys.fri.logBlowup (shape.getD b [])).toList))
        o.openedValues o.openingProof = some paths :=
      (restorePaths_map M.base.toModel (hasherOf fFS₂) _ _ _ _).trans
        (by rw [← hrowsEq, ← hidx_eq]; exact hrest_b)
    have hpaths_eq : inPaths.getD b #[] = paths := by
      rw [← hinArr, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_eq_getElem (by rw [hinLen, List.length_map, List.length_finRange]; exact hbP),
        Option.getD_some]
    have hoU : (pproof.withPaths inPaths comPaths).openingProof.inputOpenings[b]? =
        some (BatchOpening.mk o.openedValues paths) := by
      dsimp only [Proof.withPaths]
      rw [Array.getElem?_mapIdx, ho']
      dsimp only [Option.map]
      rw [hpaths_eq]
    have hpathsSz : paths.size = P.queries := by
      have h1 := restorePaths_size hrest_b
      simpa using h1
    have hver_b : Merkle.verifyOpenings (hasherOf fFS₂) ((msgM 0).inputRoots ⟨b, hb⟩)
        (batchDims sys.fri.logBlowup (shape.getD b []))
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri shape
          (pproof.withPaths inPaths comPaths).openingProof).inputRows ⟨b, hbP⟩))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri shape
          (pproof.withPaths inPaths comPaths).openingProof).inputPaths ⟨b, hbP⟩)) = true :=
      hverIn₂ ⟨b, hbP⟩
    have hroot_eq : (msgM 0).inputRoots ⟨b, hb⟩ = root := by
      rw [hmsg0]
      simp only [viewMulti, messagesMulti, ite_true, Exec.Checks.digestsIn_firstMessage,
        List.getD_eq_getElem?_getD, Array.getElem?_toList, hroot, Option.getD_some]
    have hrowsEqU : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).inputRows ⟨b, hbP⟩) =
        o.openedValues.map fun r => r.map fun row => row.map M.base.toModel := by
      refine Array.ext (by simp [hrowsSz]) fun t h1 h2 => ?_
      simp only [Array.getElem_ofFn, Array.getElem_map, modelProofMulti, queryRows]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, hoU, Option.map_some,
        Option.getD_some, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by simpa [hrowsSz] using h1), Option.getD_some]
    have hpathsEqU : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).inputPaths ⟨b, hbP⟩) =
        paths := by
      refine Array.ext (by rw [Array.size_ofFn, hpathsSz]; rfl) fun t h1 h2 => ?_
      simp only [Array.getElem_ofFn, modelProofMulti, hoU]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    rw [hroot_eq, hrowsEqU, hpathsEqU, hidx_eq] at hver_b
    refine ⟨root, o, hroot, ho, ?_⟩
    exact prunedMmcs_of_restore hrest_in
      ((Exec.Checks.verifyOpenings_inputHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
        hver_b)
  · exact absurd hb1 (by simp)

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `commitChecksMulti` under multi-arity `modelParamsMulti` from `f₁` to `f₂`. -/
private theorem commitChecks_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity) (shape : ClaimShape)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (coms : Array D_dig) (pts vals : Array EF) (ch : TensorChallenges EF)
    (inPaths comPaths : Array (Array (List D_dig)))
    (comL : List (Array (List D_dig)))
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K)
    (idxM : Fin sys.fri.numQueries → ℕ)
    (msgM : ℕ → Compiled.Msg K D_dig shape.length)
    (hmsgM : ∀ j, msgM j = viewMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
      (messagesMulti sys.fri (scheduleOfShape sys.fri shape) coms pts vals pproof.openingProof j))
    (hfs : Fri.shapeOkMultiArity (F := F) (scheduleOfShape sys.fri shape) sys.fri shape coms pts
      vals pproof.openingProof = true)
    (hag0 : AgreesTensorMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape) coms
      pts vals (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM)
    (hok_all : ∀ k : Fin sys.fri.numQueries,
      (queryResultTensorMulti (F := F) sys.fri shape (scheduleOfShape sys.fri shape) pts vals
        (pproof.withPaths #[] #[]).openingProof ch k.val).ok = true)
    (hcomPruned₁ : commitChecksMulti (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (scheduleOfShape sys.fri shape)
      pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensorMulti (F := F) sys.fri shape (scheduleOfShape sys.fri shape) pts vals
          pproof.openingProof ch k.val).map (·.rows)) = true)
    (hcomArr : comL.toArray = comPaths)
    (hcomM : (comRestoreListMulti M sys hcap shape pproof htwo (msgM 0) rT βM idxM
      (Cryptix.CertiFRI.Sponge.projHashFun f₂)).mapM id = some comL)
    (hverRun₂ : verMultiRun M sys hcap shape pproof htwo inPaths comPaths msgM rT βM idxM
      (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true) :
    commitChecksMulti (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (scheduleOfShape sys.fri shape)
      pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensorMulti (F := F) sys.fri shape (scheduleOfShape sys.fri shape) pts vals
          pproof.openingProof ch k.val).map (·.rows)) = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf fFS₂ := (hasherOf_spongeToFS s₀ f₂).symm
  have hfs0 : Fri.shapeOkMultiArity (F := F) arities sys.fri shape coms pts vals
      (pproof.withPaths #[] #[]).openingProof = true :=
    (withPaths_friShapeOkMultiArity _ sys.fri _ _ _ _ pproof #[] #[]).trans hfs
  unfold comRestoreListMulti at hcomM
  obtain ⟨hcomLen, hcomGet⟩ := getElem_of_mapM_id_eq_some hcomM
  unfold verMultiRun at hverRun₂
  have hverCom₂ := verifyWithTensor_multi_commit_of_run hverRun₂
  refine commitChecksMulti_of_open'
    (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) fun i hi => ?_
  have hiP : i < P.rounds := hi
  simp only [Fri.commitChecksMulti, List.all_eq_true, List.mem_range] at hcomPruned₁
  have hci := hcomPruned₁ i hi
  split at hci
  · next root o hroot ho =>
    let oP : CommitPhaseStep EF (PrunedPaths D_dig) := o
    have ho' : pproof.openingProof.commitPhaseOpenings[i]? = some oP := ho
    have ha_eq : arities.getD i 1 = P.logArity i := by
      dsimp only [P, modelParamsMulti, Compiled.MultiParams.logArity]
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]
    have hdims_eq : #[Dimensions.mk (2 ^ arities.getD i 1)
        (logMaxHeight sys.fri.logBlowup shape - cumLogArity arities (i + 1))].map
          (scaleWidth M.leafWidth) = P.commitDims i := by
      rw [ha_eq]
      simp only [List.map_toArray, List.map_cons, List.map_nil, scaleWidth]
      rfl
    have hrowsEq :
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[(queryResultTensorMulti (F := F) sys.fri shape arities pts vals pproof.openingProof ch
              k.val).rows.getD i #[]]).map
          (fun r => r.map fun row => Compiled.encRow M.leafEnc (row.map M.ext.toModel)) =
        Array.ofFn fun k : Fin P.queries =>
          #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
            (modelProofMulti M.toFieldModel sys.fri shape
              (pproof.withPaths #[] #[]).openingProof)
            (msgM 0) rT βM (idxM k) k i)] := by
      refine Array.ext (by simp; rfl) fun k h1 h2 => ?_
      have hk : k < P.queries := by rw [Array.size_map, Array.size_ofFn] at h1; exact h1
      simp only [Array.getElem_map, Array.getElem_ofFn]
      have hqr := rows_queryResultTensorMulti M.toFieldModel sys.fri shape arities
        (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap) hfs0 hag0 ⟨k, hk⟩ (hok_all ⟨k, hk⟩) hi
      rw [withPaths_queryResultTensorMulti'] at hqr
      have hmap1 : ∀ (x : Array EF),
          Array.map (fun row => Compiled.encRow M.leafEnc (Array.map M.ext.toModel row)) #[x] =
            #[Compiled.encRow M.leafEnc (Array.map M.ext.toModel x)] := fun x => by simp
      rw [hmap1]
      exact congrArg (fun x => #[Compiled.encRow M.leafEnc x]) hqr
    have hidx_eq : (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1)) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>> cumLogArity arities (i + 1)) := by
      congr 1; funext k; rw [hag0.index k]; rfl
    have hrest_i := hcomGet i
      (by rw [List.length_map, List.length_range]; exact hiP)
      (by rw [hcomLen, List.length_map, List.length_range]; exact hiP)
    simp only [List.getElem_map, List.getElem_range, run_restorePathsM, hhash₂, ho'] at hrest_i
    let paths := comL[i]'(by rw [hcomLen, List.length_map, List.length_range]; exact hiP)
    have hrest_com : restorePaths (friHasher M.toFieldModel (hasherOf fFS₂))
        #[⟨2 ^ arities.getD i 1,
          logMaxHeight sys.fri.logBlowup shape - cumLogArity arities (i + 1)⟩]
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>> cumLogArity arities (i + 1))
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[(queryResultTensorMulti (F := F) sys.fri shape arities pts vals pproof.openingProof ch
              k.val).rows.getD i #[]])
        oP.openingProof = some paths :=
      (restorePaths_friHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _).trans
        (by rw [hdims_eq, ← hidx_eq, hrowsEq]; exact hrest_i)
    have hpaths_eq : comPaths.getD i #[] = paths := by
      rw [← hcomArr, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_eq_getElem (by rw [hcomLen, List.length_map, List.length_range]; exact hiP),
        Option.getD_some]
    have hoU : (pproof.withPaths inPaths comPaths).openingProof.commitPhaseOpenings[i]? =
        some (CommitPhaseStep.mk oP.logArity oP.siblingValues paths) := by
      dsimp only [Proof.withPaths]
      rw [Array.getElem?_mapIdx, ho']
      dsimp only [Option.map]
      rw [hpaths_eq]
    have hpathsSz : paths.size = P.queries := by
      have h1 := restorePaths_size hrest_i
      simpa using h1
    have hver_i := hverCom₂ i hiP
    rw [hhash₂] at hver_i
    have hroot_eq : (msgM (i + 1)).commitRoot = root := by
      have hne0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
      have hle : i + 1 ≤ arities.length := hi
      rw [hmsgM (i + 1)]
      simp only [viewMulti, messagesMulti, hne0, ↓reduceIte, Nat.add_sub_cancel]
      rw [ite_eq_left hle]
      have hdig : digestsIn ((.digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then [] else
            [.base (pproof.openingProof.commitPowWitnesses.getD i 0)])) : RawMsg F EF D_dig) =
          [pproof.openingProof.commitPhaseCommits.getD i default] := by
        split_ifs <;> simp [digestsIn]
      rw [hdig]
      simp [Array.getD_eq_getD_getElem?, hroot]
    have hpathsEqU : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).commitPaths i) =
        paths := by
      refine Array.ext (by rw [Array.size_ofFn, hpathsSz]; rfl) fun t h1 h2 => ?_
      simp only [Array.getElem_ofFn, modelProofMulti, hoU]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    have hrow_u : ∀ k : Fin P.queries,
        P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
          (modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof)
          (msgM 0) rT βM (idxM k) k i =
        P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
          (modelProofMulti M.toFieldModel sys.fri shape
            (pproof.withPaths #[] #[]).openingProof)
          (msgM 0) rT βM (idxM k) k i := fun k => by
      refine commitRowTensor_congr_multi ?_ ?_ _ _ _ _ _ _
      · funext b t
        simp only [modelProofMulti, queryRows, Proof.withPaths]
        congr 2
        refine Array.ext (by simp) fun j h1 h2 => by simp [Array.getElem_map, Array.getElem_mapIdx]
      · funext j t
        simp only [modelProofMulti, siblingsMulti, Proof.withPaths, Array.getElem?_mapIdx]
        cases pproof.openingProof.commitPhaseOpenings[j]? <;> rfl
    have hrowsU_eq :
        (Array.ofFn fun k : Fin P.queries =>
          #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
            (modelProofMulti M.toFieldModel sys.fri shape
              (pproof.withPaths inPaths comPaths).openingProof)
            (msgM 0) rT βM (idxM k) k i)]) =
        (Array.ofFn fun k : Fin P.queries =>
          #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
            (modelProofMulti M.toFieldModel sys.fri shape
              (pproof.withPaths #[] #[]).openingProof)
            (msgM 0) rT βM (idxM k) k i)]) := by
      congr 1; funext k; rw [hrow_u k]
    have hver_i' := verifyOpenings_eq_true_of_eq (hasherOf fFS₂) hroot_eq hdims_eq.symm
      hidx_eq (hrowsU_eq.trans hrowsEq.symm) hpathsEqU hver_i
    refine ⟨root, oP, hroot, ho', ?_⟩
    have hrows_simp :
        (Array.ofFn (n := sys.fri.numQueries) fun t =>
          #[(((Array.ofFn fun k : Fin sys.fri.numQueries =>
              queryResultTensorMulti (F := F) sys.fri shape arities pts vals pproof.openingProof
                ch k.val).map (·.rows)).getD t.val []).getD i #[]]) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[(queryResultTensorMulti (F := F) sys.fri shape arities pts vals pproof.openingProof ch
              k.val).rows.getD i #[]]) := by
      congr 1; funext t; simp only [Exec.Checks.getD_map_ofFn]
    rw [hrows_simp]
    exact prunedMmcs_of_restore hrest_com
      ((Exec.Checks.verifyOpenings_friHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
        hver_i')
  · exact absurd hci (by simp)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper: construct `AgreesTensorMulti` from `transcriptFromTensorMulti` and transcript answers
(multi-arity). -/
private theorem agreesTensorMulti_of_transcript_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    (f₁ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (st : UStateTensor F EF D_dig) (ms₁ : ℕ → RawMsg F EF D_dig) :
    let fFS₁ := spongeToFS s₀ f₁
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let ch := transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri shape
      arities (claimValues claims) pproof.openingProof
    let msgM : ℕ → Compiled.Msg K D_dig shape.length :=
      fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
          (claimValues claims) pproof.openingProof j)
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2))),
      UAtTensor ms₁
        ((uChallengerTensor fFS₁ M.toFieldModel).observeAll st
          ((claimValues claims).toList.map .ext)) 5 (ms₁ 5) false 0 0 →
      0 < tensorNumChallenges W + tensorNumChallenges Mopen →
      (∀ i < arities.length,
        ms₁ (5 + 1 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)])) →
      ms₁ (5 + 1 + arities.length) =
        finalMessageMulti arities pproof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) →
      pproof.openingProof.finalPoly.size ≠ 0 →
      (∀ j < 5 + (P.rounds + 2), tAnsAt (chalsOf t) j = Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j) →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) (pproof.withPaths #[] #[]).openingProof
        ch msgM
        (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5))
        (fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
        (fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) := by
  intro fFS₁ shape arities P W Mopen claims ch msgM t ha5 hpos hmC hmF hfinal hans_t
  obtain ⟨hcol, hopen, hcolW, hopenW, hβ, _, hidx⟩ :=
    transcriptTailTensorMulti_ufreeTensor fFS₁ M.toFieldModel sys.fri shape arities
      pproof.openingProof 5 ha5 hpos hmC hmF hfinal
  change ch.schedule.colChallenges = _ at hcol
  change ch.schedule.openChallenges = _ at hopen
  change ch.betas = _ at hβ
  change ch.indices = _ at hidx
  have hcolSz : ch.schedule.colChallenges.size = tensorNumChallenges W := by
    rw [hcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch.schedule.openChallenges.size = tensorNumChallenges Mopen := by
    rw [hopen, List.size_toArray, List.length_map, List.length_range]
  refine
    { msg := fun _ _ => rfl
      colSize := hcolSz
      openSize := hopenSz
      colWeights := hcolW
      openWeights := hopenW
      colChals := fun b => ?_
      openChals := fun b => ?_
      beta := fun i hi => ?_
      index := fun k => ?_ }
  · dsimp only [tensorChalOfAns]
    rw [hans_t 5 (by omega)]
    have hlt : b.val < ch.schedule.colChallenges.size := by rw [hcolSz]; exact b.isLt
    have hg : ch.schedule.colChallenges[b.val]'hlt =
        Function.surjInv M.surj ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt b.val) := by
      have := Cryptix.CertiFRI.Exec.Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt k))
        (tensorNumChallenges W) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← hcol, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · dsimp only [tensorChalOfAns]
    rw [hans_t 5 (by omega)]
    have hlt : b.val < ch.schedule.openChallenges.size := by rw [hopenSz]; exact b.isLt
    have hg : ch.schedule.openChallenges[b.val]'hlt =
        Function.surjInv M.surj
          ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt (tensorNumChallenges W + b.val)) := by
      have := Cryptix.CertiFRI.Exec.Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj
          ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt (tensorNumChallenges W + k)))
        (tensorNumChallenges Mopen) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← hopen, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · have hi' : i < P.rounds := hi
    rw [ite_eq_left hi', tFieldAt, hans_t (6 + i) (by omega), hβ,
      Cryptix.CertiFRI.Exec.Transcript.getD_map_range, ite_eq_left hi, Function.surjInv_eq M.surj]
  · rw [hans_t (6 + P.rounds) (by omega), hidx, Cryptix.CertiFRI.Exec.Transcript.getD_map_range,
      ite_eq_left k.isLt]
    rfl

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: lift unpruned multi-arity `verifyClaimsFromTensorMultiArity` acceptance on `f₁` to
compiled `P.verifyWithTensor` acceptance on `projHashFun f₁`. -/
private theorem verRun_of_unprune_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    (f₁ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (st : UStateTensor F EF D_dig)
    (inPaths comPaths : Array (Array (List D_dig))) :
    let fFS₁ := spongeToFS s₀ f₁
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let ch := transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri shape
      arities (claimValues claims) pproof.openingProof
    let msgM : ℕ → Compiled.Msg K D_dig shape.length :=
      fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
          (claimValues claims) pproof.openingProof j)
    ∀ (rT : TensorChal K W Mopen) (βM : ℕ → K) (idxM : Fin P.queries → ℕ),
      claimShape claims = shape →
      Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) (pproof.withPaths #[] #[]).openingProof
        ch msgM rT βM idxM →
      verifyClaimsFromTensorMultiArity (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁)))
        (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri claims
        (pproof.withPaths inPaths comPaths).openingProof = true →
      (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen
        (tensorCoordMulti sys.fri shape arities)
        (modelProofMulti M.toFieldModel sys.fri shape
          (pproof.withPaths inPaths comPaths).openingProof)
        msgM rT βM idxM).run (Cryptix.CertiFRI.Sponge.projHashFun f₁) = true := by
  intro fFS₁ shape arities P W Mopen claims ch msgM rT βM idxM hsh hfs hag0 hvUnp₁
  simp only [verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule, Bool.and_eq_true] at hvUnp₁
  have hvtUnp₁ : verifyWithTensorMulti
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof ch = true := by
    have haux : ∀ sh, sh = shape →
        verifyWithTensorMulti
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri sh
          (scheduleOfShape sys.fri sh)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          (pproof.withPaths inPaths comPaths).openingProof
          (transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri
            sh (scheduleOfShape sys.fri sh) (claimValues claims)
            (pproof.withPaths inPaths comPaths).openingProof) = true →
        verifyWithTensorMulti
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          (pproof.withPaths inPaths comPaths).openingProof ch = true := by
      rintro _ rfl h; exact h
    exact haux (claimShape claims) hsh hvUnp₁.2.2
  have hfsU : Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof = true :=
    (withPaths_friShapeOkMultiArity _ sys.fri _ _ _ _ pproof inPaths comPaths).trans hfs
  have hagU : AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof ch msgM rT βM idxM :=
    { msg := fun j _ => congrArg (viewMulti M.toFieldModel sys.fri shape arities)
        (by cases j <;> rfl)
      colSize := hag0.colSize
      openSize := hag0.openSize
      colWeights := hag0.colWeights
      openWeights := hag0.openWeights
      colChals := hag0.colChals
      openChals := hag0.openChals
      beta := hag0.beta
      index := hag0.index }
  obtain ⟨_, hmc⟩ := modelChecksTensorMulti_of_verifyWithTensorMulti M.toFieldModel sys.fri
    shape arities (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap)
    (scheduleOfShape_sum_le hcap) (hasherOf fFS₁) hfsU hagU hvtUnp₁
  exact (P.run_verifyWithTensor W Mopen (tensorCoordMulti sys.fri shape arities)
    (Cryptix.CertiFRI.Sponge.projHashFun f₁) _ _ _ _ _).trans hmc

omit [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `verifyWithTensorMulti` across two pruned MMCS hasher pairs. -/
private theorem verifyWithTensorMulti_transfer
    (inH₁ inH₂ : MerkleHasher F D_dig) (friH₁ friH₂ : MerkleHasher EF D_dig)
    (params : FriParams) (shape : ClaimShape) (arities : List ℕ) (commitments : Array D_dig)
    (points values : Array EF)
    (proof : FriProof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (ch : TensorChallenges EF)
    (hvt₁ : verifyWithTensorMulti (prunedMmcs inH₁) (prunedMmcs friH₁) params shape arities
      commitments points values proof ch = true)
    (hin : inputChecks (prunedMmcs inH₁) params shape commitments proof.inputOpenings ch.indices =
      true →
      inputChecks (prunedMmcs inH₂) params shape commitments proof.inputOpenings ch.indices = true)
    (hcom : (∀ k : Fin params.numQueries,
        (queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).ok =
          true) →
      commitChecksMulti (prunedMmcs friH₁) params.numQueries (logMaxHeight params.logBlowup shape)
        arities proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).map
            (·.rows)) = true →
      commitChecksMulti (prunedMmcs friH₂) params.numQueries (logMaxHeight params.logBlowup shape)
        arities proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).map
            (·.rows)) = true) :
    verifyWithTensorMulti (prunedMmcs inH₂) (prunedMmcs friH₂) params shape arities commitments
      points values proof ch = true := by
  have hsplit : (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun k =>
        decide (ch.indices.getD k 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks (prunedMmcs inH₁) params shape commitments proof.inputOpenings ch.indices
      && (Array.ofFn fun k : Fin params.numQueries =>
        queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).all
          (·.ok)
      && commitChecksMulti (prunedMmcs friH₁) params.numQueries
        (logMaxHeight params.logBlowup shape) arities
        proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).map
            (·.rows))) = true := hvt₁
  simp only [Bool.and_eq_true] at hsplit
  obtain ⟨⟨⟨⟨⟨hpowB, hidxSzB⟩, hidxLtB⟩, hin₁⟩, hqOk⟩, hcom₁⟩ := hsplit
  have hok_all : ∀ k : Fin params.numQueries,
      (queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).ok =
        true := fun k => by
    have h := Array.all_eq_true.mp hqOk k.val (by rw [Array.size_ofFn]; exact k.isLt)
    rwa [Array.getElem_ofFn] at h
  show (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun k =>
        decide (ch.indices.getD k 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks (prunedMmcs inH₂) params shape commitments proof.inputOpenings ch.indices
      && (Array.ofFn fun k : Fin params.numQueries =>
        queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).all
          (·.ok)
      && commitChecksMulti (prunedMmcs friH₂) params.numQueries
        (logMaxHeight params.logBlowup shape) arities
        proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensorMulti (F := F) params shape arities points values proof ch k.val).map
            (·.rows))) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hpowB, hidxSzB⟩, hidxLtB⟩, hin hin₁⟩, hqOk⟩, hcom hok_all hcom₁⟩

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer multi-arity `inputChecks` from `f₁` to `f₂` via `restorePinnedPathsMultiHashM`
and `P.verifyWithTensor`. -/
private theorem restore_hin_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgMulti M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      (∀ k, idxM k = ch.indices.getD k.val 0) →
      inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        sys.fri shape (claims.map (·.commitment)) pproof.openingProof.inputOpenings ch.indices =
          true →
      (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = some (inPaths, comPaths) →
      verMultiRun M sys hcap shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        sys.fri shape (claims.map (·.commitment)) pproof.openingProof.inputOpenings ch.indices =
          true := by
  intro shape arities P W Mopen claims msgM t inPaths comPaths rT βM idxM
    hidxM hinPruned₁ hrestRun₂ hverRun₂
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf (spongeToFS s₀ f₂) :=
    (hasherOf_spongeToFS s₀ f₂).symm
  rw [restorePinnedPathsMultiHashM, run_bind, run_bind] at hrestRun₂
  split at hrestRun₂
  · next inL _ hinM _ =>
    rw [run_pure, Option.some.injEq, Prod.mk.injEq] at hrestRun₂
    rw [run_mapM_oc] at hinM
    unfold verMultiRun at hverRun₂
    have hverIn₂ := verifyWithTensor_multi_input_of_run hverRun₂
    exact inputChecks_congr_multi s₀ M sys hcap pproof pins htwo ζ z0 ch inPaths comPaths inL
      idxM msgM rfl hidxM hinPruned₁ hrestRun₂.1 hinM (fun b => by rw [← hhash₂]; exact hverIn₂ b)
  · rw [run_pure] at hrestRun₂
    exact absurd hrestRun₂ (by simp)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract the per-round commit-path restoration list from `restorePinnedPathsMultiHashM`. -/
private theorem restorePinnedPathsMultiHashM_com
    (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width)
      (5 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2)))
    (ζ z0 : EF) (hζ_t : rep M (tFieldAt (chalsOf t) 4) = ζ)
    (hz0_t : rep M (tFieldAt (chalsOf t) 0) = z0)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x)
    (inPaths comPaths : Array (Array (List D_dig)))
    (h : (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t).run g =
      some (inPaths, comPaths)) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
    let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
    let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
    ∃ comL, comL.toArray = comPaths ∧
      (comRestoreListMulti M sys hcap shape pproof htwo (pinnedMsgMulti M sys pproof ζ z0 pins 0)
        rT βM idxM g).mapM id = some comL := by
  subst hζ_t; subst hz0_t
  rw [restorePinnedPathsMultiHashM, run_bind, run_bind] at h
  split at h
  · next _ comL _ hcomM =>
    rw [run_pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [run_mapM_oc] at hcomM
    exact ⟨comL, h.2, hcomM⟩
  · rw [run_pure] at h
    exact absurd h (by simp)

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer multi-arity `commitChecksMulti` from `f₁` to `f₂` via
`restorePinnedPathsMultiHashM` and `P.verifyWithTensor`. -/
private theorem restore_hcom_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgMulti M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      rep M (tFieldAt (chalsOf t) 4) = ζ →
      rep M (tFieldAt (chalsOf t) 0) = z0 →
      Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims)
        (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM →
      (∀ k : Fin sys.fri.numQueries,
        (queryResultTensorMulti (F := F) sys.fri shape arities (claimPoints claims)
          (claimValues claims) pproof.openingProof ch k.val).ok = true) →
      commitChecksMulti (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) arities
        pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin sys.fri.numQueries =>
          queryResultTensorMulti (F := F) sys.fri shape arities (claimPoints claims)
            (claimValues claims) pproof.openingProof ch k.val).map (·.rows)) = true →
      (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = some (inPaths, comPaths) →
      verMultiRun M sys hcap shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      commitChecksMulti (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) arities
        pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin sys.fri.numQueries =>
          queryResultTensorMulti (F := F) sys.fri shape arities (claimPoints claims)
            (claimValues claims) pproof.openingProof ch k.val).map (·.rows)) = true := by
  intro shape arities P W Mopen claims msgM t inPaths comPaths rT βM idxM
    hζ_t hz0_t hfs hag0 hok hcomPruned₁ hrestRun₂ hverRun₂
  obtain ⟨comL, hcomArr, hcomM⟩ := restorePinnedPathsMultiHashM_com M sys hcap pproof pins htwo t
    ζ z0 hζ_t hz0_t (Cryptix.CertiFRI.Sponge.projHashFun f₂) inPaths comPaths hrestRun₂
  have f0 := commitChecks_congr_multi s₀ M sys hcap shape (f₁ := f₁) (f₂ := f₂) pproof htwo
    (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) ch inPaths comPaths comL
    rT βM idxM msgM
  have f1 := f0 (fun _ => rfl) hfs hag0
    (fun k => by rw [withPaths_queryResultTensorMulti']; exact hok k)
  exact f1 hcomPruned₁ hcomArr hcomM hverRun₂

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer multi-arity `verifyWithTensorMulti` from `f₁` to `f₂` given matching restored
paths and compiled verifier acceptance on `f₂`. -/
private theorem verifyWithTensorMulti_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgMulti M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      rep M (tFieldAt (chalsOf t) 4) = ζ →
      rep M (tFieldAt (chalsOf t) 0) = z0 →
      Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims)
        (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM →
      verifyWithTensorMulti
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁)))) sys.fri
        shape arities (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        pproof.openingProof ch = true →
      (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = some (inPaths, comPaths) →
      verMultiRun M sys hcap shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      verifyWithTensorMulti
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂)))) sys.fri
        shape arities (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        pproof.openingProof ch = true :=
  fun t inPaths comPaths hζ_t hz0_t hfs hag0 hvt₁ hrestRun₂ hverRun₂ =>
    verifyWithTensorMulti_transfer _ _ _ _ sys.fri _ _ _ _ _ _ ch hvt₁
      (fun hin₁ => restore_hin_congr_multi s₀ M sys hcap pproof pins htwo ζ z0 ch t inPaths
        comPaths (fun k => hag0.index k) hin₁ hrestRun₂ hverRun₂)
      (fun hok hcom₁ => restore_hcom_congr_multi s₀ M sys hcap pproof pins htwo ζ z0 ch t inPaths
        comPaths hζ_t hz0_t hfs hag0 hok hcom₁ hrestRun₂ hverRun₂)

/-- Helper: multi-arity `checkAfterChallengesPinned` congruence from `shardCompPinnedMultiSponge`
outcome. -/
private theorem checkAfterChallengesPinned_congr_multi
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (hcap : 0 < sys.fri.maxLogArity) (hfixed : sys.FixedOk)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (m0 pm mid : RawMsg F EF D_dig) (pins : Array (Array EF))
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hpm : digestsIn pm = [])
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D_dig K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompPinnedMultiSponge s₀ M sys B pproof m0 pm mid pins) l₀ b l₁)
    (hf₁ : ∀ x y, l₁.dlookup x = some y → f₁ x = y)
    (hf₂ : ∀ x y, l₁.dlookup x = some y → f₂ x = y)
    (hshape : Stark.shapeOk sys pproof = true)
    (hpins : shardPinsOk sys pproof.active pins = true)
    (β γ acc z0 : EF) (s : UStateTensor F EF D_dig)
    (hz0 : z0 = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor
      (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA (spongeToFS s₀ f₁)
          (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j))
      s 3 (.ext γ :: mid) false 0 0)
    (hcheck₁ : checkAfterChallengesPinned true
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      (uChallengerTensor (spongeToFS s₀ f₁) M.toFieldModel) sys pproof s β γ acc z0 pins = true) :
    (∀ j < 5,
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j =
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₂)
        (fun j => nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₂)
            (nextMsgPinned true M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j) ∧
    checkAfterChallengesPinned true
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      (uChallengerTensor (spongeToFS s₀ f₂) M.toFieldModel) sys pproof s β γ acc z0 pins = true := by
  set fFS₁ := spongeToFS s₀ f₁
  set fFS₂ := spongeToFS s₀ f₂
  set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) true
    M sys (pproof.withPaths #[] #[]) m0 pm mid pins
  set ms₁ := fun j => next j (fsTranscriptA fFS₁ next j)
  obtain ⟨htwo, inPaths, comPaths, hrestRun₁, hcheckUnp₁⟩ :=
    unprune_checkPinnedMulti M sys hcap hfixed fFS₁ pproof m0 pm mid pins hshape hpins β γ acc z0
      s hz0 hγ hs hcheck₁
  set shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  set arities := scheduleOfShape sys.fri shape
  set P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  set W := maxWidth shape
  set Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  set rMax := pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (pinnedSpongeDigCap B) (5 + (P.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  unfold shardCompPinnedMultiSponge at hout
  rw [dite_eq_left hcap, dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f₁ hder hf₁
      (fun j _ => digestsIn_nextMsgPinned_le true M sys B _ m0 pm mid pins hm0 hpm hmid j _))
      False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hf₁' : ∀ x y, l'.dlookup x = some y → f₁ x = y :=
      fun x y h => hf₁ x y (dlookup_of_prefix h (hrestOut.prefix.trans hver.prefix))
    have hf₂' : ∀ x y, l'.dlookup x = some y → f₂ x = y :=
      fun x y h => hf₂ x y (dlookup_of_prefix h (hrestOut.prefix.trans hver.prefix))
    have hf₁'' : ∀ x y, l''.dlookup x = some y → f₁ x = y :=
      fun x y h => hf₁ x y (dlookup_of_prefix h hver.prefix)
    have hf₂'' : ∀ x y, l''.dlookup x = some y → f₂ x = y :=
      fun x y h => hf₂ x y (dlookup_of_prefix h hver.prefix)
    obtain ⟨_, _, htl₁, _, _⟩ := outcome_deriveSpongeA (l_fin := l₁) (r := rMax) f₁ hder hf₁' hr_le
    obtain ⟨_, _, htl₂, _, _⟩ := outcome_deriveSpongeA (l_fin := l₁) (r := rMax) f₂ hder hf₂' hr_le
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hf₁''
      rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge, htl₁, hrestRun₁ _ (hasherOf_spongeToFS s₀ f₁).symm] at h1
      exact h1.symm
    subst hoptEq
    dsimp only at hver
    obtain ⟨_, hans_eq, hans_ms1⟩ := answer_congr_of_fsTranscript_eq next htl₁ htl₂
    refine ⟨fun j hj => hans_eq j (by omega), ?_⟩
    obtain ⟨hmc_eq, hζ_val, ha5⟩ := mainChallenges_congr_pinned true s₀ M sys pproof m0 pm mid
      pins hshape γ z0 s hz0 hγ hs (fun j hj => hans_ms1 j (by omega))
    simp only [checkAfterChallengesPinned, Bool.and_eq_true, ↓reduceIte] at hcheck₁ hcheckUnp₁ ⊢
    change (((zetaOk pproof (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta = true ∧
          pinningPointOk sys.fri.logBlowup pproof z0 = true) ∧
        tensorCapOk sys.fri (claimShape (openingClaimsPinned sys pproof
          (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta z0 pins)) = true) ∧
      verifyClaimsFromTensorMultiArity (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
        (uChallengerTensor fFS₂ M.toFieldModel)
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).state sys.fri
        (openingClaimsPinned sys pproof
          (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta z0 pins)
        pproof.openingProof = true) ∧
      constraintsOk sys pproof β γ acc
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).alpha
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta = true
    rw [← hmc_eq]
    set mc := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) s pproof
    set claims := openingClaimsPinned sys pproof mc.zeta z0 pins
    obtain ⟨⟨⟨⟨hzetaOk, hpinOk⟩, hcapOk⟩, hv₁⟩, hconstr⟩ := hcheck₁
    refine ⟨⟨⟨⟨hzetaOk, hpinOk⟩, hcapOk⟩, ?_⟩, hconstr⟩
    have hsh : claimShape claims = shape := by
      rw [claimShape_openingClaimsPinned sys pproof hshape hfixed mc.zeta z0 pins hpins,
        ← M.degree_eq]
    have hact_ne : ¬ (activeIndices pproof.active).isEmpty := by
      have h := hshape
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
    have hpos : 0 < tensorNumChallenges W + tensorNumChallenges Mopen :=
      pos_tensorChallenges_starkShapePinned sys M.extData.d hact_ne pproof.logDegrees
    simp only [verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
      verifyFromTensorWithSchedule, Bool.and_eq_true] at hv₁ ⊢
    obtain ⟨hwu, hfs_c, hvt₁⟩ := hv₁
    refine ⟨hwu, hfs_c, ?_⟩
    have hfs : Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true := by
      have h : Fri.shapeOkMultiArity (F := F) (scheduleOfShape sys.fri (claimShape claims)) sys.fri
          (claimShape claims) (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          pproof.openingProof = true := hfs_c
      exact (show ∀ sh, sh = shape →
        Fri.shapeOkMultiArity (F := F) (scheduleOfShape sys.fri sh) sys.fri sh
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          pproof.openingProof = true → _ by rintro _ rfl h'; exact h') (claimShape claims) hsh h
    have hfinal : pproof.openingProof.finalPoly.size ≠ 0 := by
      have h := hfs
      simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.2]
      exact (Nat.two_pow_pos _).ne'
    have hmC : ∀ i < arities.length,
        ms₁ (5 + 1 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)]) := fun i hi => by
      rw [show 5 + 1 + i = i + 6 by omega]
      show messagesMulti sys.fri arities #[] #[] #[] (pproof.withPaths #[] #[]).openingProof (i + 1) = _
      rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi),
        Nat.add_sub_cancel]
      rfl
    have hmF : ms₁ (5 + 1 + arities.length) =
        finalMessageMulti arities pproof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) := by
      rw [show 5 + 1 + arities.length = arities.length + 6 by omega]
      show messagesMulti sys.fri arities #[] #[] #[] (pproof.withPaths #[] #[]).openingProof
        (arities.length + 1) = _
      rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)]
      rfl
    have hPr : P.rounds = arities.length := rfl
    have htail_eq :
        transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
          arities (claimValues claims) pproof.openingProof =
        transcriptFromTensorMulti (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri shape
          arities (claimValues claims) pproof.openingProof :=
      uChallengerTensor_transcriptTailMulti_congr M.toFieldModel sys.fri shape arities
        pproof.openingProof 5 ha5 hpos hmC hmF hfinal (fun j hj => hans_ms1 (5 + j) (by rw [hPr]; omega))
    have hans_t : ∀ j < 5 + (P.rounds + 2), tAnsAt (chalsOf t) j =
        Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j := fun j hj => by
      rw [htl₁]; exact tAnsAt_chalsOf_fsTranscriptA_S fFS₁ next hj
    have hag0 := agreesTensorMulti_of_transcript_multi s₀ M sys hcap f₁ pproof pins htwo mc.zeta
      z0 mc.state ms₁ t ha5 hpos hmC hmF hfinal hans_t
    have hζ_t : rep M (tFieldAt (chalsOf t) 4) = mc.zeta := by
      show rep M (tAnsAt (chalsOf t) 4).field = _
      rw [hans_t 4 (by omega), hζ_val]
    have hz0_t : rep M (tFieldAt (chalsOf t) 0) = z0 := by
      show rep M (tAnsAt (chalsOf t) 0).field = _
      rw [hans_t 0 (by omega), hz0]; rfl
    have hrestRun₂ : (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = some (inPaths, comPaths) := by
      have h := hrestOut.run_eq hf₂''
      rwa [Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at h
    have hverRun₁ := verRun_of_unprune_multi s₀ M sys hcap f₁ pproof pins htwo mc.zeta z0 mc.state
      inPaths comPaths _ _ _ hsh hfs hag0 hcheckUnp₁.1.2
    have hverRun₂ :
        verMultiRun M sys hcap shape pproof htwo inPaths comPaths
          (pinnedMsgMulti M sys pproof mc.zeta z0 pins)
          (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5))
          (fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
          (fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)
          (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true := by
      unfold verMultiRun pinnedMsgMulti
      have h1 := hver.run_eq hf₁
      have h2 := hver.run_eq hf₂
      rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at h1 h2
      have hmsg_eq : (fun j => viewMulti M.toFieldModel sys.fri shape arities
          (messagesMulti sys.fri arities
            ((openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins).map
              (·.commitment))
            (claimPoints (openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins))
            (claimValues (openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins))
            (pproof.withPaths inPaths comPaths).openingProof j)) =
          (fun j => viewMulti M.toFieldModel sys.fri shape arities
            (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
              (claimValues claims) pproof.openingProof j)) := by
        funext j; rw [hζ_t, hz0_t]; rfl
      rw [hmsg_eq] at h1 h2
      have hb : b = true := Eq.trans h1.symm hverRun₁
      exact Eq.trans h2 hb
    have hvt₁' : verifyWithTensorMulti
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
        (transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
          arities (claimValues claims) pproof.openingProof) = true := by
      exact (show ∀ sh, sh = shape →
          verifyWithTensorMulti
            (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
            (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri sh
            (scheduleOfShape sys.fri sh)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
            (transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri sh
              (scheduleOfShape sys.fri sh) (claimValues claims) pproof.openingProof) = true →
          verifyWithTensorMulti
            (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
            (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
            (transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
              arities (claimValues claims) pproof.openingProof) = true by
        rintro _ rfl h; exact h) (claimShape claims) hsh hvt₁
    have hvt₂ := verifyWithTensorMulti_congr_multi s₀ M sys hcap pproof pins htwo mc.zeta z0 _ t
      inPaths comPaths hζ_t hz0_t hfs hag0 hvt₁' hrestRun₂ hverRun₂
    suffices ∀ (sh : ClaimShape), sh = shape →
        verifyWithTensorMulti (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
          (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) sys.fri sh
          (scheduleOfShape sys.fri sh)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
          (transcriptFromTensorMulti (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri sh
            (scheduleOfShape sys.fri sh) (claimValues claims) pproof.openingProof) = true from
      this (claimShape claims) hsh
    rintro sh rfl
    rw [← htail_eq]
    exact hvt₂

/-- **Query-completeness congruence of `batchPinnedPrunedSpongeAccepts`** (both binary and
multi-arity): if `batchComp` ran to an outcome log `l` on which two oracles `f₁` and `f₂` agree,
then acceptance of a covered attempt `a` under `f₁` implies acceptance under `f₂`. -/
theorem batchPinnedPrunedSpongeAccepts_congr_of_outcome
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    {a : PAttemptPruned F EF D_dig}
    {l₀ l : Log (STAnsSponge F EF D_dig K fslots slots width)} {b : Bool}
    (hout : Outcome (batchComp s₀ M sys B multiArity a) l₀ b l)
    (hf₁ : ∀ x y, l.dlookup x = some y → f₁ x = y)
    (hf₂ : ∀ x y, l.dlookup x = some y → f₂ x = y)
    (hcov : BatchCoveredPinned sys B a)
    (hacc₁ : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f₁ a = true) :
    batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f₂ a = true := by
  set fFS₁ := spongeToFS s₀ f₁
  set fFS₂ := spongeToFS s₀ f₂
  set chal₁ := uChallengerTensor fFS₁ M.toFieldModel
  set chal₂ := uChallengerTensor fFS₂ M.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg F EF D_dig := batchFirstMessage sys pre
  set pm : RawMsg F EF D_dig := pinnedMessage a.pinned
  have hacc' := hacc₁
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc'
  have hsz : pre.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, a.batch.proofs[i]? = some proof :=
    fun i hdr hh => ⟨a.batch.proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  have hshardOk : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      shardOkPinned multiArity (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) chal₁ sys
        (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).2.2
        (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).1
        (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).2.1
        (chal₁.sampleExt (chal₁.observeAll UStateTensor.init m0)).1 i hdr
        (a.pinned.getD i #[]) proof = true := fun i hdr proof hh hp => by
    refine hall ((hdr, proof), i) ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, hp⟩
  have hparts : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees := by
    intro i hdr proof hh hp
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  have hm0 : (digestsIn m0).length ≤ B.shards + 1 :=
    digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.covered.shards
  have hpmd : digestsIn pm = [] := digestsIn_pinnedMessage a.pinned
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hne
  obtain ⟨hdr0, hh0⟩ : ∃ hdr0, pre.headers[0]? = some hdr0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  obtain ⟨proof0, hproof0⟩ := hproofOf 0 hdr0 hh0
  have hpm : pm ≠ [] := by
    obtain ⟨hshape0, hactive0, -⟩ := hparts 0 hdr0 proof0 hh0 hproof0
    have hne0 : activeIndices proof0.active ≠ [] := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hnil
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [hnil] at this
      exact absurd this (by decide)
    have hact0 : proof0.active.size = sys.circuits.size := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.2
    exact pinnedMessage_ne_nil hpinsOk (Array.mem_of_getElem? hh0) (hactive0 ▸ hact0)
      (hactive0 ▸ hne0) hmainW
  have hpinsShard : ∀ i hdr, pre.headers[i]? = some hdr →
      shardPinsOk sys hdr.active (a.pinned.getD i #[]) = true := by
    intro i hdr hh
    have hp := hpinsOk
    simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
    obtain ⟨hpsz, hpall⟩ := hp
    have hi : i < pre.headers.size := (Array.getElem?_eq_some_iff.mp hh).1
    have hi_pin : i < a.pinned.size := by rw [hpsz]; exact hi
    have hpi : a.pinned[i]? = some (a.pinned.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi_pin, Option.getD_some]
    refine hpall (hdr, a.pinned.getD i #[]) (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨hh, hpi⟩
  -- Helper: per-shard `checkAfterChallengesPinned` congruence + first 5 answers equality.
  have hshard_step : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      (∀ j < 5,
        Cryptix.CertiFRI.Exec.Transcript.answer fFS₁
          (fun j => nextMsgPinned multiArity M sys (proof.withPaths #[] #[]) m0 pm [observeNat i]
            (a.pinned.getD i #[]) j
            (fsTranscriptA fFS₁
              (nextMsgPinned multiArity M sys (proof.withPaths #[] #[]) m0 pm [observeNat i]
                (a.pinned.getD i #[])) j)) j =
        Cryptix.CertiFRI.Exec.Transcript.answer fFS₂
          (fun j => nextMsgPinned multiArity M sys (proof.withPaths #[] #[]) m0 pm [observeNat i]
            (a.pinned.getD i #[]) j
            (fsTranscriptA fFS₂
              (nextMsgPinned multiArity M sys (proof.withPaths #[] #[]) m0 pm [observeNat i]
                (a.pinned.getD i #[])) j)) j) ∧
      checkAfterChallengesPinned multiArity
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) chal₂ sys proof
        (chal₁.observe
          (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
            UStateTensor.init m0)).2 pm)).2.2 (observeNat i))
        (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).1
        (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).2.1
        (claimsAccumulator
          (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
            UStateTensor.init m0)).2 pm)).1
          (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
            UStateTensor.init m0)).2 pm)).2.1 hdr.claims).2
        (chal₁.sampleExt (chal₁.observeAll UStateTensor.init m0)).1
        (a.pinned.getD i #[]) = true := by
    intro i hdr proof hh hp
    have hi : i < B.shards :=
      lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hh).1 hcov.covered.shards
    have hk : (a.batch.proofs.toList.take B.shards)[i]? = some proof := by
      rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hp
    obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
      outcome_shardsCompPinnedSponge s₀ M sys B multiArity _ _ _ _ 0 hout i hk
    rw [Nat.zero_add] at hcomp
    have hf₁' : ∀ x y, l₁.dlookup x = some y → f₁ x = y := fun x y h => hf₁ x y (dlookup_of_prefix h hl₁)
    have hf₂' : ∀ x y, l₁.dlookup x = some y → f₂ x = y := fun x y h => hf₂ x y (dlookup_of_prefix h hl₁)
    set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity M sys
      (proof.withPaths #[] #[]) m0 pm [observeNat i] (a.pinned.getD i #[])
    set ms₁ := fun j => next j (fsTranscriptA fFS₁ next j)
    obtain ⟨hz, _, hγ, hs⟩ := pinnedChallenges_ufree M fFS₁ m0 pm (ms := ms₁) rfl rfl hpm
      (by
        show [Observation.ext (rep M (tLastField (fsTranscriptA fFS₁ next 2)))] = _
        rw [tLastField_fsTranscriptA_S fFS₁ next 1]; rfl)
    have hs' := hs.observe fFS₁ M.toFieldModel (observeNat i)
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hshape, hactive⟩, _⟩, _⟩, _, hcheck⟩ := h
    have hpinsP : shardPinsOk sys proof.active (a.pinned.getD i #[]) = true := by
      rw [← hactive]; exact hpinsShard i hdr hh
    cases multiArity with
    | false =>
      exact checkAfterChallengesPinned_congr_bin s₀ M sys B hfixed proof m0 pm [observeNat i]
        (a.pinned.getD i #[]) hm0 hpmd (fun o ho => ⟨_, List.mem_singleton.mp ho⟩)
        hcomp hf₁' hf₂' hshape hpinsP _ _ _ _ _ hz hγ hs' hcheck
    | true =>
      exact checkAfterChallengesPinned_congr_multi s₀ M sys B (hcap rfl) hfixed proof m0 pm
        [observeNat i] (a.pinned.getD i #[]) hm0 hpmd (fun o ho => ⟨_, List.mem_singleton.mp ho⟩)
        hcomp hf₁' hf₂' hshape hpinsP _ _ _ _ _ hz hγ hs' hcheck
  -- From shard 0, prove `(z0, β, γ, s)` for `chal₁` and `chal₂` are identical!
  have hans0 := (hshard_step 0 hdr0 proof0 hh0 hproof0).1
  set next0 := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity M sys
    (proof0.withPaths #[] #[]) m0 pm [observeNat 0] (a.pinned.getD 0 #[])
  set ms₁₀ := fun j => next0 j (fsTranscriptA fFS₁ next0 j)
  set ms₂₀ := fun j => next0 j (fsTranscriptA fFS₂ next0 j)
  obtain ⟨hz₁, hβ₁, hγ₁, _⟩ := pinnedChallenges_ufree M fFS₁ m0 pm (ms := ms₁₀) rfl rfl hpm
    (by
      show [Observation.ext (rep M (tLastField (fsTranscriptA fFS₁ next0 2)))] = _
      rw [tLastField_fsTranscriptA_S fFS₁ next0 1]; rfl)
  obtain ⟨hz₂, hβ₂, hγ₂, _⟩ := pinnedChallenges_ufree M fFS₂ m0 pm (ms := ms₂₀) rfl rfl hpm
    (by
      show [Observation.ext (rep M (tLastField (fsTranscriptA fFS₂ next0 2)))] = _
      rw [tLastField_fsTranscriptA_S fFS₂ next0 1]; rfl)
  have hz_eq : (chal₁.sampleExt (chal₁.observeAll UStateTensor.init m0)).1 =
      (chal₂.sampleExt (chal₂.observeAll UStateTensor.init m0)).1 := by
    rw [hz₁, hz₂, hans0 0 (by omega)]
  have hβ_eq : (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
        UStateTensor.init m0)).2 pm)).1 =
      (lookupChallenges chal₂ (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
        UStateTensor.init m0)).2 pm)).1 := by
    rw [hβ₁, hβ₂, hans0 1 (by omega)]
  have hγ_eq : (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
        UStateTensor.init m0)).2 pm)).2.1 =
      (lookupChallenges chal₂ (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
        UStateTensor.init m0)).2 pm)).2.1 := by
    rw [hγ₁, hγ₂, hans0 2 (by omega)]
  have hst_eq : (lookupChallenges chal₁ (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
        UStateTensor.init m0)).2 pm)).2.2 =
      (lookupChallenges chal₂ (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
        UStateTensor.init m0)).2 pm)).2.2 := by
    have hβ_eq' : (chal₁.sampleExt (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
          UStateTensor.init m0)).2 pm)).1 =
        (chal₂.sampleExt (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
          UStateTensor.init m0)).2 pm)).1 := hβ_eq
    have hγ_eq' : (chal₁.sampleExt (chal₁.observe
          (chal₁.sampleExt (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
            UStateTensor.init m0)).2 pm)).2
          (.ext (chal₁.sampleExt (chal₁.observeAll (chal₁.sampleExt (chal₁.observeAll
            UStateTensor.init m0)).2 pm)).1))).1 =
        (chal₂.sampleExt (chal₂.observe
          (chal₂.sampleExt (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
            UStateTensor.init m0)).2 pm)).2
          (.ext (chal₂.sampleExt (chal₂.observeAll (chal₂.sampleExt (chal₂.observeAll
            UStateTensor.init m0)).2 pm)).1))).1 := hγ_eq
    -- In `uChallengerTensor`, `observe`, `observeAll`, and `(sampleExt s).2` do not depend on `f`.
    have hobs_indep : ∀ s o, chal₁.observe s o = chal₂.observe s o := fun _ _ => rfl
    have hobsAll_indep : ∀ s os, chal₁.observeAll s os = chal₂.observeAll s os := fun _ _ => rfl
    have hse2_indep : ∀ s, (chal₁.sampleExt s).2 = (chal₂.sampleExt s).2 := fun _ => rfl
    unfold lookupChallenges
    dsimp only
    rw [hobs_indep, hγ_eq', hse2_indep, hobs_indep, hβ_eq', hse2_indep, hobsAll_indep, hse2_indep,
      hobsAll_indep]
  -- Now reassemble `batchPinnedPrunedSpongeAccepts` for `f₂`!
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨?_, ?_⟩, ?_⟩
  · rwa [← hβ_eq, ← hγ_eq]
  · rintro ⟨⟨hdr, proof⟩, i⟩ hmem
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList] at hmem
    obtain ⟨hh, hp⟩ := hmem
    have h1 := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h1 ⊢
    obtain ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, hcl, _⟩ := h1
    refine ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, ?_, ?_⟩
    · rwa [← hβ_eq, ← hγ_eq]
    · rw [← hst_eq, ← hβ_eq, ← hγ_eq, ← hz_eq]
      change checkAfterChallengesPinned multiArity
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) chal₂ sys proof
        (chal₁.observe _ (observeNat i)) _ _ _ _ _ = true
      exact (hshard_step i hdr proof hh hp).2
  · rwa [← hβ_eq, ← hγ_eq]

end AcceptCongr

/-! ### 8D. Unconditional Standard-QRO Soundness Theorems (Zero Assumed `hAcc`) -/

section UncondStdQroTheorems

private theorem nonempty_of_isUnitState_prod {X W : Type*} [Fintype X] [Fintype W]
    {ψ0 : QState (X × W)} (hψ0 : IsUnitState ψ0) : Nonempty X := by
  by_contra h
  have hemp : (Finset.univ : Finset (X × W)) = ∅ := by
    ext ⟨x, _⟩
    exact False.elim (h ⟨x⟩)
  unfold IsUnitState sqNorm at hψ0
  rw [hemp, Finset.sum_empty] at hψ0
  norm_num at hψ0

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem card_digest_le_card_of_obs {X Y : Type} [Fintype D_dig] [Nonempty D_dig]
    [Fintype Y] [Nonempty Y]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hx : ∃ x : X, (bridge.decQuery x).isSome) :
    (Fintype.card D_dig : ℝ) ≤ (Fintype.card Y : ℝ) := by
  obtain ⟨x, hdecx⟩ := hx
  let y0 : Y := Classical.arbitrary Y
  obtain ⟨z0, hz0⟩ := Option.isSome_iff_exists.mp (hObsSome x y0 hdecx)
  obtain ⟨S, hScard, hSmem⟩ := hObs x z0
  have hy0_mem : y0 ∈ S := hSmem y0 hz0
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨y0, hy0_mem⟩
  have hDpos : (0 : ℝ) < (Fintype.card D_dig : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := D_dig)
  have hle : (1 : ℝ) ≤ (1 / (Fintype.card D_dig : ℝ)) * (Fintype.card Y : ℝ) := h1.trans hScard
  rw [one_div_mul_eq_div, one_le_div hDpos] at hle
  exact hle

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem compInDomain_deriveSpongeA_one {X : Type}
    {encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X}
    {s₀ : D_dig}
    {next : ∀ i, Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) i →
      RawMsg F EF D_dig}
    {digCap : ℕ → ℕ}
    {f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q} :
    ∀ {k : ℕ}, 1 ≤ k →
      CompInDomain encQuery (deriveSpongeA s₀ next digCap k) f →
      CompInDomain encQuery (deriveSpongeA s₀ next digCap 1) f
  | 0, hk, _ => absurd hk (by omega)
  | 1, _, h => h
  | k + 2, _, h => by
    rw [deriveSpongeA, compInDomain_bind] at h
    exact compInDomain_deriveSpongeA_one (k := k + 1) (by omega) h.1

omit [DecidableEq F] [DecidableEq EF] in
private theorem exists_encQuery_some_of_accepts_compInDomain {X : Type}
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    {f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    {a : PAttemptPruned F EF D_dig}
    (hacc : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true)
    (hcov : BatchCoveredPinned sys B a)
    (hdom : CompInDomain encQuery (batchComp s₀ M sys B multiArity a) f) :
    ∃ q, (encQuery q).isSome := by
  set fFS := spongeToFS s₀ f
  set chal := uChallengerTensor fFS M.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg F EF D_dig := batchFirstMessage sys pre
  set pm : RawMsg F EF D_dig := pinnedMessage a.pinned
  have hacc' := hacc
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨_, hall⟩, _⟩ := hacc'
  have hsz : pre.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hne
  have h0p : 0 < a.batch.proofs.size := hsz ▸ h0
  have h0B : 0 < B.shards := lt_of_lt_of_le h0 hcov.covered.shards
  obtain ⟨hdr0, hh0⟩ : ∃ hdr0, pre.headers[0]? = some hdr0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  obtain ⟨proof0, hp0⟩ : ∃ proof0, a.batch.proofs[0]? = some proof0 :=
    ⟨_, Array.getElem?_eq_getElem h0p⟩
  have hshard0 : shardOkPinned multiArity (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS))) chal sys
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).2.2
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).1
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).2.1
      (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 0 hdr0
      (a.pinned.getD 0 #[]) proof0 = true := by
    refine hall ((hdr0, proof0), 0) ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh0, hp0⟩
  simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at hshard0
  obtain ⟨⟨⟨⟨hshape0, hactive0⟩, _⟩, _⟩, _, hcheck0⟩ := hshard0
  have hpm : pm ≠ [] := by
    have hne0 : activeIndices proof0.active ≠ [] := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hnil
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [hnil] at this
      exact absurd this (by decide)
    have hact0 : proof0.active.size = sys.circuits.size := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.2
    exact pinnedMessage_ne_nil hpinsOk (Array.mem_of_getElem? hh0) (hactive0 ▸ hact0)
      (hactive0 ▸ hne0) hmainW
  have hpinsP : shardPinsOk sys proof0.active (a.pinned.getD 0 #[]) = true := by
    have hp := hpinsOk
    simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
    obtain ⟨hpsz, hpall⟩ := hp
    have hi_pin : 0 < a.pinned.size := by rw [hpsz]; exact h0
    have hpi : a.pinned[0]? = some (a.pinned.getD 0 #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi_pin, Option.getD_some]
    rw [← hactive0]
    refine hpall (hdr0, a.pinned.getD 0 #[]) (List.mem_iff_getElem?.mpr ⟨0, ?_⟩)
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨hh0, hpi⟩
  set next0 := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity M sys
    (proof0.withPaths #[] #[]) m0 pm [observeNat 0] (a.pinned.getD 0 #[])
  set ms0 := fun j => next0 j (fsTranscriptA fFS next0 j)
  obtain ⟨hz, _, hγ, hs⟩ := pinnedChallenges_ufree M fFS m0 pm (ms := ms0) rfl rfl hpm
    (by
      show [Observation.ext (rep M (tLastField (fsTranscriptA fFS next0 2)))] = _
      rw [tLastField_fsTranscriptA_S fFS next0 1]; rfl)
  have hs' := hs.observe fFS M.toFieldModel (observeNat 0)
  have htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d proof0.active proof0.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) := by
    cases multiArity with
    | false =>
      exact (unprune_checkPinned M sys hfixed fFS proof0 m0 pm [observeNat 0] (a.pinned.getD 0 #[])
        hshape0 hpinsP _ _ _ _ _ hz hγ hs' hcheck0).1
    | true =>
      exact (unprune_checkPinnedMulti M sys (hcap rfl) hfixed fFS proof0 m0 pm [observeNat 0]
        (a.pinned.getD 0 #[]) hshape0 hpinsP _ _ _ _ _ hz hγ hs' hcheck0).1
  have htake : ∃ rest, a.batch.proofs.toList.take B.shards = proof0 :: rest := by
    cases hl : a.batch.proofs.toList.take B.shards with
    | nil =>
      have hlen := congrArg List.length hl
      simp only [List.length_take, Array.length_toList, List.length_nil] at hlen
      omega
    | cons p rest =>
      have hget : (a.batch.proofs.toList.take B.shards)[0]? = some p := by simp [hl]
      rw [List.getElem?_take_of_lt h0B, Array.getElem?_toList, hp0, Option.some.injEq] at hget
      exact ⟨rest, by rw [hget]⟩
  obtain ⟨rest, htake⟩ := htake
  unfold batchComp at hdom
  rw [htake] at hdom
  simp only [shardsCompPinnedSponge, compInDomain_bind] at hdom
  have hdom_sh : CompInDomain encQuery
      (shardCompPinnedSponge s₀ M sys B multiArity proof0 m0 pm [observeNat 0]
        (a.pinned.getD 0 #[])) f := hdom.1
  have hdom_d1 : CompInDomain encQuery
      (deriveSpongeA s₀ next0 (pinnedSpongeDigCap B) 1) f := by
    cases multiArity with
    | false =>
      change CompInDomain encQuery
        (shardCompPinnedBinSponge s₀ M sys B proof0 m0 pm [observeNat 0] (a.pinned.getD 0 #[])) f
        at hdom_sh
      rw [shardCompPinnedBinSponge, dite_eq_left htwo] at hdom_sh
      dsimp only at hdom_sh
      rw [compInDomain_bind] at hdom_sh
      exact compInDomain_deriveSpongeA_one (by omega) hdom_sh.1
    | true =>
      change CompInDomain encQuery
        (shardCompPinnedMultiSponge s₀ M sys B proof0 m0 pm [observeNat 0] (a.pinned.getD 0 #[])) f
        at hdom_sh
      rw [shardCompPinnedMultiSponge, dite_eq_left (hcap rfl), dite_eq_left htwo] at hdom_sh
      dsimp only at hdom_sh
      rw [compInDomain_bind] at hdom_sh
      exact compInDomain_deriveSpongeA_one (by omega) hdom_sh.1
  have hm0_le : (digestsIn (next0 0 .nil)).length ≤ pinnedSpongeDigCap B 0 := by
    have : next0 0 .nil = m0 := rfl
    rw [this]
    simpa [pinnedSpongeDigCap, starkSpongeDigCap] using
      digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.covered.shards
  simp only [deriveSpongeA, OracleComp.bind, ite_eq_left hm0_le, compInDomain_bind] at hdom_d1
  have hsteps := hdom_d1.1
  cases hsp : splitToSponge (next0 0 .nil) with
  | nil => exact absurd hsp (splitToSponge_ne_nil _)
  | cons st rest_sp =>
    rw [hsp] at hsteps
    exact ⟨.chal 0 s₀ st, hsteps.1⟩

/-- **Unconditional Standard-QRO Soundness for CertiFRI's Concrete Executable Pinned STARK Verifier
(`stdQro_verifyBatchPinned_uncond_of_pinPcsStep`)** — ZERO assumed `hAcc`!

For any `Q`-query quantum adversary `advU` interacting with a uniform classical random oracle
`H : X → Y` via any reversible permutation oracle `permOracleV opY` (including `xorOracleV`),
the average probability over uniform `H : X → Y` that `advU` outputs a covered attempt `a`
satisfying `P_att a` and `FalseStmt a` (e.g. `¬ BatchHasWitness M sys a`) whose verifier queries
lie in `encQuery`'s domain and which is **accepted by CertiFRI's concrete executable verifier**
`batchPinnedPrunedSpongeAccepts` against `bridge.oracleOf encQuery H` is at most
`32 * (Q + Nv)^2 * εmax + 96 * (Q + Nv)^3 / |D_dig| + 2 * Nv / |Y|`,
for any verifier query budget `Nv ≥ B.shards * shardQueriesPinnedSponge sys B twoAdicity`. -/
theorem stdQro_verifyBatchPinned_uncond_of_pinPcsStep
    [Fintype K] [Fintype D_dig] [Nonempty D_dig]
    {W_aux X Y : Type} [Fintype W_aux] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF D_dig) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF D_dig → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned F EF D_dig)
    (FalseStmt : PAttemptPruned F EF D_dig → Prop)
    (hFalse : ∀ (l : Log (STAnsSponge F EF D_dig K fslots slots width))
      (f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x) a,
      FalseStmt a → BatchViolatesPinnedJ s₀ M sys θ l f a)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
        true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      P_att (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
        (bridge.oracleOf encQuery H) ∧
      FalseStmt (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) +
        2 * (Nv : ℝ) / (Fintype.card Y : ℝ) := by
  have : Nonempty X := nonempty_of_isUnitState_prod hψ0
  let x0 : X := Classical.arbitrary X
  let comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) Bool := fun a =>
    bridge.compileComp encQuery (batchComp s₀ M sys B multiArity (attempt a))
  let P_std : (X × (Y × W_aux)) → (X → Y) → Prop := fun a H =>
    batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
      true ∧
    BatchCoveredPinned sys B (attempt a) ∧
    P_att (attempt a) ∧
    CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
      (bridge.oracleOf encQuery H) ∧
    FalseStmt (attempt a)
  let E : VerState X Y W_aux Nv → Prop := fun s =>
    let a := attempt (verSavedAdv s)
    BatchCoveredPinned sys B a ∧ P_att a ∧ FalseStmt a ∧
    ∃ H : X → Y,
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) a = true ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity a) (bridge.oracleOf encQuery H) ∧
      (∀ (k : Fin Nv) (x : X), verTrX s k = some x → H x = verTrY s k) ∧
      (∀ k : Fin Nv, verTrX s k =
        nextQueryAt (trYFun y0 (verTrY s)) k.val (comp (verSavedAdv s)))
  let _ : DecidablePred E := Classical.decPred E
  let _ : DecidablePred (DbHasSpongeBad bridge s₀
    (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
    (collapseDoomed (sdoomedPinnedL M sys V θ B Pd))) := Classical.decPred _
  have hPE : ∀ a H, P_std a H →
      E (verFullPerm comp opY x0 y0 Nv H (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 Nv)))) := by
    intro a H ⟨hacc, hcov, hPatt, hdom, hfls⟩
    obtain ⟨hSaved, hTrX, hTrY⟩ := verFullPerm_spec comp opY x0 y0 hopY Nv H a
    dsimp only [E]
    rw [hSaved]
    refine ⟨hcov, hPatt, hfls, H, hacc, hdom, ?_, hTrX⟩
    intro k x htx
    have hk := hTrY k
    rw [htx, Option.getD_some] at hk
    exact hk.symm
  have hrec := stdQro_classicalVerifier_recording_bound comp opY x0 y0 hopY hAdvU hψ0 Q Nv P_std E hPE
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have himp : ∀ s : COState (VerState X Y W_aux Nv) X Y,
      (E s.1 ∧ ∀ (k : Fin Nv) (x : X), verTrX s.1 k = some x → s.2 x = some (verTrY s.1 k)) →
      DbHasSpongeBad bridge s₀
        (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
        (collapseDoomed (sdoomedPinnedL M sys V θ B Pd)) s.2 := by
    intro s ⟨hE, hRec⟩
    obtain ⟨hcov, hPatt, hfls, H, haccH, hdomH, hTrH, hTrNext⟩ := hE
    let a := attempt (verSavedAdv s.1)
    have hqb : (comp (verSavedAdv s.1)).QueryBound Nv :=
      (queryBound_compileComp bridge encQuery
        (queryBound_batchComp s₀ M sys B multiArity a)).mono hNv
    have hStep : ∀ k < Nv, ∀ x,
        nextQueryAt (trYFun y0 (verTrY s.1)) k (comp (verSavedAdv s.1)) = some x →
        trYFun y0 (verTrY s.1) k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hXH, hXTr⟩ :=
      exists_outcome_of_verTrace hqb H (trYFun y0 (verTrY s.1)) hStep
    have hXD : ∀ x y, lX.dlookup x = some y → s.2 x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : verTrX s.1 ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : verTrY s.1 ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    obtain ⟨l_ver, hout_ver, hlH, hlD⟩ :=
      outcome_of_compileComp_recorded bridge encQuery hEnc hObsSome houtX hXH hXD hdomH
    let f_D : ∀ q, STAnsSponge F EF D_dig K fslots slots width q :=
      fun q => ((bridge.dbLog s.2).dlookup q).getD (bridge.oracleOf encQuery H q)
    have hfD : ∀ q v, (bridge.dbLog s.2).dlookup q = some v → f_D q = v := by
      intro q v hqv; simp [f_D, hqv]
    have hlfD : ∀ q v, l_ver.dlookup q = some v → f_D q = v :=
      fun q v hqv => hfD q v (hlD q v hqv)
    have haccD : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f_D a = true :=
      batchPinnedPrunedSpongeAccepts_congr_of_outcome s₀ M sys B multiArity hcap hfixed hmainW
        hout_ver hlH hlfD hcov haccH
    have houtD : Outcome (batchComp s₀ M sys B multiArity a)
        (bridge.dbLog s.2) ((comp (verSavedAdv s.1)).run H) (bridge.dbLog s.2) :=
      outcome_of_dlookup_subset hout_ver hlD
    have hforge : ForgePinnedWith bridge s₀ M sys θ B multiArity P_att
        (fun st : VerState X Y W_aux Nv => attempt (verSavedAdv st)) s :=
      ⟨⟨f_D, hfD, haccD, hcov, ⟨bridge.dbLog s.2, _, houtD⟩, hFalse _ _ _ hfls⟩, hPatt⟩
    exact forgePinnedWith_implies_flip_or_collision bridge s₀ M sys θ B multiArity hcap
      V Pd hP P_att hdecV hshardV hplain h2 hfixed hheightOk hmainW hθρ hθ1
      (fun st : VerState X Y W_aux Nv => attempt (verSavedAdv st)) s hforge
  have hmono := measProb_mono himp
    (liftAdv (verFinalOfComp x0 Nv)
      (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv)))
  have hdb_eq := measProb_db_liftAdv (isUnitary_verFinalOfComp (Y := Y) (W_aux := W_aux) x0 Nv)
    (DbHasSpongeBad bridge s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedPinnedL M sys V θ B Pd)))
    (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv))
  have hrbr : RbrSound (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedPinnedL M sys V θ B Pd))
      (fun _ => εmax) :=
    rbrSound_collapseDoomed h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedPinnedL hεpcs hθ0 hθ1 hgap hL hfslots hstep hlen m hd).mono_right
          (hε msgs.length))
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
  have hbad := compressed_oracle_sponge_bad_bound bridge hObs hExtract (s₀ := s₀) hrbr
    (fun _ _ => le_rfl) h0 (isUnitary_permOracleV opY)
    (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (fun _ => rfl) (Q + Nv)
  have hco_le : measProb (fun s : COState (VerState X Y W_aux Nv) X Y =>
        E s.1 ∧ ∀ (k : Fin Nv) (x : X), verTrX s.1 k = some x → s.2 x = some (verTrY s.1 k))
      (liftAdv (verFinalOfComp x0 Nv)
        (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv))) ≤
      32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) := by
    calc _ ≤ measProb (fun s : COState (VerState X Y W_aux Nv) X Y =>
              DbHasSpongeBad bridge s₀
                (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
                (collapseDoomed (sdoomedPinnedL M sys V θ B Pd)) s.2)
            (liftAdv (verFinalOfComp x0 Nv)
              (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv))) := hmono
      _ = measProb (fun s : COState (VerState X Y W_aux Nv) X Y =>
              DbHasSpongeBad bridge s₀
                (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
                (collapseDoomed (sdoomedPinnedL M sys V θ B Pd)) s.2)
            (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv)) := hdb_eq
      _ ≤ _ := hbad
  exact hrec.trans (add_le_add hco_le le_rfl)

set_option maxRecDepth 4000 in
/-- Absorption of Zhandry's `2 * Nv / |Y|` recording error alongside the `C₁ = 32, C₂ = 96`
compressed-oracle bound over 32-byte `Digest` (`|Y| ≥ 2 ^ 256`, `εmax ≤ (3 / 4) / 2 ^ 133`,
`Q + Nv ≤ 2 ^ 64`) into `(7 / 8) * ((Q + Nv) / 2 ^ 64) ^ 2`. -/
private theorem v6_qrom_q1_bound_with_recording {εmax : ℝ} {Q Nv : ℕ} {cardY : ℝ}
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (hQ : Q + Nv ≤ 2 ^ 64)
    (hY : (2 : ℝ) ^ 256 ≤ cardY) :
    32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * εmax +
      96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
      2 * (Nv : ℝ) / cardY ≤
      (7 / 8 : ℝ) * (((Q + Nv : ℝ) / 2 ^ 64) ^ 2) := by
  set N : ℝ := (Q + Nv : ℝ)
  have hN_cast : ((Q + Nv : ℕ) : ℝ) = N := Nat.cast_add Q Nv
  have hN_nn : 0 ≤ N := by positivity
  have hN_le : N ≤ (2 : ℝ) ^ 64 := by
    rw [← hN_cast]; exact_mod_cast hQ
  have hterm1 : 32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * εmax ≤ (3 / 4 : ℝ) * ((N / 2 ^ 64) ^ 2) := by
    rw [hN_cast]
    calc 32 * N ^ 2 * εmax ≤ 32 * N ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) :=
          mul_le_mul_of_nonneg_left hε_v6 (by positivity)
      _ = (3 / 4 : ℝ) * ((N / 2 ^ 64) ^ 2) := by ring
  have hterm2 : 96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 ≤ (1 / 16 : ℝ) * ((N / 2 ^ 64) ^ 2) := by
    rw [hN_cast]
    have hN3 : N ^ 3 ≤ (2 : ℝ) ^ 64 * N ^ 2 := by
      calc N ^ 3 = N * N ^ 2 := by ring
        _ ≤ (2 : ℝ) ^ 64 * N ^ 2 := mul_le_mul_of_nonneg_right hN_le (sq_nonneg N)
    calc 96 * N ^ 3 / (2 : ℝ) ^ 256
        ≤ 96 * ((2 : ℝ) ^ 64 * N ^ 2) / (2 : ℝ) ^ 256 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN3 (by norm_num)) (by positivity)
      _ = (96 / (2 : ℝ) ^ 64) * ((N / 2 ^ 64) ^ 2) := by ring
      _ ≤ (1 / 16 : ℝ) * ((N / 2 ^ 64) ^ 2) := by
          exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hterm3 : 2 * (Nv : ℝ) / cardY ≤ (1 / 16 : ℝ) * ((N / 2 ^ 64) ^ 2) := by
    rcases Nat.eq_zero_or_pos Nv with rfl | hNv_pos
    · simp only [Nat.cast_zero, mul_zero, zero_div]
      positivity
    · have h1_le_Nv : (1 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hNv_pos
      have hNv_le_N : (Nv : ℝ) ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) Q]
      have hNv_le_sq : (Nv : ℝ) ≤ N ^ 2 := by nlinarith
      have hY_pos : (0 : ℝ) < cardY := lt_of_lt_of_le (by positivity) hY
      calc 2 * (Nv : ℝ) / cardY
          ≤ 2 * (Nv : ℝ) / (2 : ℝ) ^ 256 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hY
        _ ≤ 2 * N ^ 2 / (2 : ℝ) ^ 256 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNv_le_sq (by norm_num))
              (by positivity)
        _ = (2 / (2 : ℝ) ^ 128) * ((N / 2 ^ 64) ^ 2) := by ring
        _ ≤ (1 / 16 : ℝ) * ((N / 2 ^ 64) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  linarith

/-- **Unconditional 64-Bit Standard-QRO Soundness over 32-Byte `Cryptix.CertiFRI.P3.Digest`
(`(7 / 8) * ((Q + Nv) / 2 ^ 64) ^ 2`)** — core bound implying `≤ ((Q + Nv) / 2 ^ 64) ^ 2`,
`< 1`, and `≤ 1 / 2 ^ (2 * s)`. Zero assumed `hAcc` and arbitrary `sys.maxLogDegree`. -/
private theorem stdQro64_verifyBatchPinned_digest32_uncond_core [Fintype K]
    {W_aux X Y : Type} [Fintype W_aux] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF Cryptix.CertiFRI.P3.Digest) Cryptix.CertiFRI.P3.Digest
      (HashQuery K Cryptix.CertiFRI.P3.Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    (FalseStmt : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hFalse : ∀ (l : Log (STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width))
      (f : ∀ x, STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width x) a,
      FalseStmt a → BatchViolatesPinnedJ s₀ M sys θ l f a)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
        true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      P_att (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
        (bridge.oracleOf encQuery H) ∧
      FalseStmt (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv : ℝ) / 2 ^ 64) ^ 2) := by
  by_cases hx : ∃ x : X, (bridge.decQuery x).isSome
  · have hcardD : (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) = (2 : ℝ) ^ 256 := by
      rw [Cryptix.CertiFRI.P3.card_digest]; norm_num
    have hY : (2 : ℝ) ^ 256 ≤ (Fintype.card Y : ℝ) := by
      rw [← hcardD]
      exact card_digest_le_card_of_obs bridge hObs hObsSome hx
    have hmain := stdQro_verifyBatchPinned_uncond_of_pinPcsStep bridge encQuery hEnc hObs hObsSome
      hExtract s₀ M sys θ B multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed
      hheightOk hθ0 hθ1 hgap hL hεpcs hfslots hstep hε h0 opY y0 hopY hAdvU hψ0 Q Nv hNv attempt
      FalseStmt hFalse
    rw [hcardD] at hmain
    exact hmain.trans (v6_qrom_q1_bound_with_recording hε_v6 hQ hY)
  · have hzero : ∀ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) = 0 := by
      intro H
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hnot : ¬ (batchPinnedPrunedSpongeAccepts s₀ M sys multiArity
            (bridge.oracleOf encQuery H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a)) := by
        rintro ⟨hacc, hcov, _, hdom, _⟩
        obtain ⟨q, hq⟩ := exists_encQuery_some_of_accepts_compInDomain encQuery s₀ M sys B
          multiArity hcap hfixed hmainW hacc hcov hdom
        obtain ⟨x, hqx⟩ := Option.isSome_iff_exists.mp hq
        exact hx ⟨x, by simp [hEnc q x hqx]⟩
      simp [proj, hnot]
    simp only [hzero, Finset.sum_const_zero, mul_zero]
    positivity

/-- **Unconditional 64-Bit Standard-QRO Soundness over 32-Byte `Cryptix.CertiFRI.P3.Digest`**:
`≤ ((Q + Nv) / 2 ^ 64) ^ 2` for all `Q + Nv ≤ 2 ^ 64`, with ZERO assumed `hAcc` and arbitrary
`sys.maxLogDegree`. -/
theorem stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep [Fintype K]
    {W_aux X Y : Type} [Fintype W_aux] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF Cryptix.CertiFRI.P3.Digest) Cryptix.CertiFRI.P3.Digest
      (HashQuery K Cryptix.CertiFRI.P3.Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    (FalseStmt : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hFalse : ∀ (l : Log (STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width))
      (f : ∀ x, STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width x) a,
      FalseStmt a → BatchViolatesPinnedJ s₀ M sys θ l f a)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
        true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      P_att (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
        (bridge.oracleOf encQuery H) ∧
      FalseStmt (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  have h := stdQro64_verifyBatchPinned_digest32_uncond_core bridge encQuery hEnc hObs hObsSome
    hExtract s₀ M sys θ B multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed
    hheightOk hθ0 hθ1 hgap hL hεpcs hfslots hstep hε h0 hε_v6 opY y0 hopY hAdvU hψ0 hQ hNv attempt
    FalseStmt hFalse
  nlinarith [sq_nonneg ((Q + Nv : ℝ) / 2 ^ 64)]

/-- **Unconditional Sub-Unit (`< 1`) 64-Bit Standard-QRO Soundness over 32-Byte `Digest`**
for all `Q + Nv ≤ 2 ^ 64`. Zero assumed `hAcc` and arbitrary `sys.maxLogDegree`. -/
theorem stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_sub_one [Fintype K]
    {W_aux X Y : Type} [Fintype W_aux] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF Cryptix.CertiFRI.P3.Digest) Cryptix.CertiFRI.P3.Digest
      (HashQuery K Cryptix.CertiFRI.P3.Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    (FalseStmt : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hFalse : ∀ (l : Log (STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width))
      (f : ∀ x, STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width x) a,
      FalseStmt a → BatchViolatesPinnedJ s₀ M sys θ l f a)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
        true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      P_att (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
        (bridge.oracleOf encQuery H) ∧
      FalseStmt (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) < 1 := by
  have h := stdQro64_verifyBatchPinned_digest32_uncond_core bridge encQuery hEnc hObs hObsSome
    hExtract s₀ M sys θ B multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed
    hheightOk hθ0 hθ1 hgap hL hεpcs hfslots hstep hε h0 hε_v6 opY y0 hopY hAdvU hψ0 hQ hNv attempt
    FalseStmt hFalse
  have hle1 : (Q + Nv : ℝ) / 2 ^ 64 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : ((Q + Nv : ℕ) : ℝ) ≤ ((2 ^ 64 : ℕ) : ℝ) := by exact_mod_cast hQ
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using this
  have hnn : 0 ≤ (Q + Nv : ℝ) / 2 ^ 64 := by positivity
  have hsq : ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 ≤ 1 := by nlinarith
  linarith

/-- **Unconditional Quadratic Advantage Decay (`≤ 1 / 2 ^ (2 * s)`) 64-Bit Standard-QRO Soundness
over 32-Byte `Digest`** for any `s ≤ 64` and `Q + Nv ≤ 2 ^ (64 - s)`.
Zero assumed `hAcc` and arbitrary `sys.maxLogDegree`. -/
theorem stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_decay [Fintype K]
    {W_aux X Y : Type} [Fintype W_aux] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF Cryptix.CertiFRI.P3.Digest) Cryptix.CertiFRI.P3.Digest
      (HashQuery K Cryptix.CertiFRI.P3.Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (hNv : B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    (FalseStmt : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hFalse : ∀ (l : Log (STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width))
      (f : ∀ x, STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width x) a,
      FalseStmt a → BatchViolatesPinnedJ s₀ M sys θ l f a)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
        true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      P_att (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
        (bridge.oracleOf encQuery H) ∧
      FalseStmt (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  have hQ64 : Q + Nv ≤ 2 ^ 64 := hQ.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le 64 s))
  have h := stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep bridge encQuery hEnc hObs
    hObsSome hExtract s₀ M sys θ B multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW
    hfixed hheightOk hθ0 hθ1 hgap hL hεpcs hfslots hstep hε h0 hε_v6 opY y0 hopY hAdvU hψ0 hQ64
    hNv attempt FalseStmt hFalse
  refine h.trans ?_
  have hdiv : (Q + Nv : ℝ) / 2 ^ 64 ≤ 1 / (2 : ℝ) ^ s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow : (2 : ℝ) ^ (64 - s) * (2 : ℝ) ^ s = (2 : ℝ) ^ 64 := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    have hQr : (Q + Nv : ℝ) ≤ (2 : ℝ) ^ (64 - s) := by
      have : ((Q + Nv : ℕ) : ℝ) ≤ ((2 ^ (64 - s) : ℕ) : ℝ) := by exact_mod_cast hQ
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using this
    calc (Q + Nv : ℝ) * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (64 - s) * (2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hQr (by positivity)
      _ = (2 : ℝ) ^ 64 := hpow
  have hsq : ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 ≤ (1 / (2 : ℝ) ^ s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv 2
  refine hsq.trans_eq ?_
  rw [div_pow, one_pow, ← pow_mul, mul_comm s 2]

end UncondStdQroTheorems

end UnconditionalStdQro

end Cryptix.CertiFRI.Qrom
