import CertiFriProofs.Qrom.CompressedOracle
import CertiFriProofs.Exec.Stark.SoundnessPinnedBatch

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
   Directly applies `CertiFri.Exec.Stark.verifyBatchPinnedPrunedSpongeJ_good` to prove that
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
   and `< 1` at `Q + Nv ≤ 2 ^ 64` over 32-byte `CertiFri.P3.Digest`.
-/

namespace CertiFri.Qrom

open scoped BigOperators
open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri
  CertiFri.Oracle CertiFri.Oracle.MerkleRO CertiFri.PcsRbr OracleComp
  CertiFri.Exec CertiFri.Exec.Stark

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
    (hG : CertiFri.Oracle.FractionLE G ε)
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
      CertiFri.Oracle.FractionLE (fun u : Y => Bad (Function.update D x (some u))) ε_enter)
    (hLeave : ∀ D x, dbSize D ≤ k → D x = none → Bad D →
      CertiFri.Oracle.FractionLE (fun u : Y => ¬ Bad (Function.update D x (some u))) ε_leave)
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
        have hG_frac : CertiFri.Oracle.FractionLE G ε_leave :=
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
        have hB_frac : CertiFri.Oracle.FractionLE B ε_enter :=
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
      CertiFri.Oracle.FractionLE (fun u : Y => Bad (Function.update D x (some u))) (ε_enter k))
    (hLeave : ∀ k D x, dbSize D ≤ k → D x = none → Bad D →
      CertiFri.Oracle.FractionLE (fun u : Y => ¬ Bad (Function.update D x (some u))) (ε_leave k))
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
Directly invokes `CertiFri.Exec.Stark.verifyBatchPinnedPrunedSpongeJ_good` (zero abstract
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
      CertiFri.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      CertiFri.Oracle.FractionLE p e →
      CertiFri.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    {s₀ : D_dig} {r : ℕ}
    {doomed : ∀ i, Transcript (SpongeStarkIMsg F EF D_dig K) (UTensorChal K fslots slots width) i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    {k : ℕ} {D0 : X → Option Y} {x : X}
    (hsz : dbSize D0 ≤ k) (hx : D0 x = none)
    (hno : ¬ DbHasSpongeBad bridge s₀ r doomed D0) :
    CertiFri.Oracle.FractionLE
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
  have hFracDig : CertiFri.Oracle.FractionLE
      (fun u : Y => ∃ z ∈ BadDigs, bridge.obs x u = some z)
      (3 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) := by
    have hlist := CertiFri.Oracle.FractionLE.exists_mem_list BadDigs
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
  have hFracFlip : CertiFri.Oracle.FractionLE FlipAtD0 ε_rbr := by
    unfold FlipAtD0
    cases hdec : bridge.decQuery x with
    | none => exact CertiFri.Oracle.FractionLE.false.mono_right hε0
    | some q =>
      cases q with
      | other _ => exact CertiFri.Oracle.FractionLE.false.mono_right hε0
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
        · refine (CertiFri.Oracle.FractionLE.false.mono_right hε0).mono_left fun u hu => ?_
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
      CertiFri.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    {s₀ : D_dig} {r : ℕ}
    {doomed : ∀ i, Transcript (SpongeStarkIMsg F EF D_dig K) (UTensorChal K fslots slots width) i → Prop}
    {k : ℕ} {D0 : X → Option Y} {x : X}
    (hsz : dbSize D0 ≤ k) (hx : D0 x = none)
    (hbad0 : DbHasSpongeBad bridge s₀ r doomed D0) :
    CertiFri.Oracle.FractionLE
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
  have hFracIn : CertiFri.Oracle.FractionLE
      (fun u : Y => ∃ z ∈ InList, bridge.obs x u = some z)
      (2 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) := by
    have hlist := CertiFri.Oracle.FractionLE.exists_mem_list InList (fun z _ => hObs x z)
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
      CertiFri.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      CertiFri.Oracle.FractionLE p e →
      CertiFri.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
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
      CertiFri.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      CertiFri.Oracle.FractionLE p e →
      CertiFri.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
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
      CertiFri.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      CertiFri.Oracle.FractionLE p e →
      CertiFri.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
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

/-- **End-to-End 64-bit QROM Soundness over 32-byte `CertiFri.P3.Digest` (`|Digest| = 2 ^ 256`)**
for both `verifyBatchTensorPinned` (`multiArity = false`) and
`verifyBatchTensorMultiArityPinned` (`multiArity = true`): at `εmax ≤ (3 / 4) / 2 ^ 133` and
`Q + Nv ≤ 2 ^ 64`, `measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 64) ^ 2`. -/
theorem qrom64_verifyBatchPinned_digest32
    (bridge : SpongeDbBridge F EF CertiFri.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : CertiFri.P3.Digest),
      CertiFri.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card CertiFri.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      CertiFri.Oracle.FractionLE p e →
      CertiFri.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : CertiFri.P3.Digest) (M : StarkModel F EF K) (sys : System F CertiFri.P3.Digest)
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
    (attempt : X × W → PAttemptPruned F EF CertiFri.P3.Digest)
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

/-- Strict sub-unit 64-bit QROM corollary over 32-byte `CertiFri.P3.Digest`:
`measProb (ForgePinned ...) (runAlg alg (Q + Nv)) < 1` for all `Q + Nv ≤ 2 ^ 64`. -/
theorem qrom64_verifyBatchPinned_digest32_sub_one
    (bridge : SpongeDbBridge F EF CertiFri.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : CertiFri.P3.Digest),
      CertiFri.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card CertiFri.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      CertiFri.Oracle.FractionLE p e →
      CertiFri.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : CertiFri.P3.Digest) (M : StarkModel F EF K) (sys : System F CertiFri.P3.Digest)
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
    (attempt : X × W → PAttemptPruned F EF CertiFri.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv)) < 1 := by
  let m := qrom_bcs_model_verifyBatchPinned bridge hObs hExtract s₀ M sys θ B multiArity hplain h2
    hmainW hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    hpcs hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_sub_one_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    hε_v6 hQ

/-- Quadratic advantage decay corollary over 32-byte `CertiFri.P3.Digest`:
for any `s ≤ 64` and `Q + Nv ≤ 2 ^ (64 - s)`,
`measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom64_verifyBatchPinned_digest32_decay
    (bridge : SpongeDbBridge F EF CertiFri.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : CertiFri.P3.Digest),
      CertiFri.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card CertiFri.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      CertiFri.Oracle.FractionLE p e →
      CertiFri.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : CertiFri.P3.Digest) (M : StarkModel F EF K) (sys : System F CertiFri.P3.Digest)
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
    (attempt : X × W → PAttemptPruned F EF CertiFri.P3.Digest)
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

/-- **End-to-End 128-bit QROM Soundness over 64-byte `CertiFri.P3.Digest64` (`|Digest64| = 2 ^ 512`)**
for both `verifyBatchTensorPinned` (`multiArity = false`) and
`verifyBatchTensorMultiArityPinned` (`multiArity = true`): at `εmax ≤ (3 / 4) / 2 ^ 261` and
`Q + Nv ≤ 2 ^ 128`, `measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 128) ^ 2`. -/
theorem qrom128_verifyBatchPinned_digest64
    (bridge : SpongeDbBridge F EF CertiFri.P3.Digest64 K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : CertiFri.P3.Digest64),
      CertiFri.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card CertiFri.P3.Digest64 : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      CertiFri.Oracle.FractionLE p e →
      CertiFri.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : CertiFri.P3.Digest64) (M : StarkModel F EF K) (sys : System F CertiFri.P3.Digest64)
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
    (attempt : X × W → PAttemptPruned F EF CertiFri.P3.Digest64)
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
(`multiArity = false`) over 32-byte `CertiFri.P3.Digest`. -/
theorem qrom64_verifyBatchTensorPinned_digest32
    (bridge : SpongeDbBridge F EF CertiFri.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : CertiFri.P3.Digest),
      CertiFri.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card CertiFri.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      CertiFri.Oracle.FractionLE p e →
      CertiFri.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : CertiFri.P3.Digest) (M : StarkModel F EF K) (sys : System F CertiFri.P3.Digest)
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
    (hpcs : ∀ (v : ShardView F EF CertiFri.P3.Digest K) (hs : SupportedP M sys v),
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
    (attempt : X × W → PAttemptPruned F EF CertiFri.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B false attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B false attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 :=
  qrom64_verifyBatchPinned_digest32 bridge hObs hExtract s₀ M sys θ B false hplain h2 hmainW
    hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
    hε_v6 hV alg hO hQ attempt

/-- Specialized 64-bit QROM soundness for variable-arity `verifyBatchTensorMultiArityPinned`
(`multiArity = true`) over 32-byte `CertiFri.P3.Digest`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_digest32
    (bridge : SpongeDbBridge F EF CertiFri.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : CertiFri.P3.Digest),
      CertiFri.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card CertiFri.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      CertiFri.Oracle.FractionLE p e →
      CertiFri.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : CertiFri.P3.Digest) (M : StarkModel F EF K) (sys : System F CertiFri.P3.Digest)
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
    (hpcs : ∀ (v : ShardView F EF CertiFri.P3.Digest K) (hs : SupportedP M sys v),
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
    (attempt : X × W → PAttemptPruned F EF CertiFri.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B true attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B true attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 :=
  qrom64_verifyBatchPinned_digest32 bridge hObs hExtract s₀ M sys θ B true hplain h2 hmainW
    hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    ⟨hcap, hpcs⟩ hε h0 hε_v6 hV alg hO hQ attempt

end EndToEndPinnedQrom

end CertiFri.Qrom
