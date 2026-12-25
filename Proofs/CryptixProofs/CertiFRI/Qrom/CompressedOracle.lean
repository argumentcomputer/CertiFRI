import CryptixProofs.CertiFRI.Theory.Oracle.FiatShamir
import CryptixProofs.CertiFRI.Qrom.BcsLiftInterface

/-!
# Unconditional Mechanization of Zhandry's Compressed-Oracle QROM Lifting (Tier 2)

This module formalizes finite-dimensional quantum query algorithms and Zhandry's
compressed-oracle technique (CRYPTO 2019) completely inside Lean 4 with **zero**
custom axioms and **zero** `sorry`s.

## Structure

1. **Finite-dimensional quantum state & unitary algebra**:
   * `QState S := S → ℂ`, `sqNorm ψ := ∑ s, ‖ψ s‖ ^ 2`, `normQ ψ := Real.sqrt (sqNorm ψ)`,
     `IsUnitState ψ := sqNorm ψ = 1`.
   * `IsUnitary U`: `ℂ`-linear and `sqNorm`-preserving.
   * `proj P ψ` (subspace projection) and `measProb P ψ := sqNorm (proj P ψ)`.
   * Core Hilbert-space lemmas: `normQ_add_le` (Minkowski / Cauchy–Schwarz),
     `normQ_proj_le`, `measProb_eq_normQ_sq`, `measProb_or_le`, `normQ_proj_unitary_step`.
2. **Compressed-oracle state space & `Q`-query induction**:
   * `COState A X Y := A × (X → Option Y)`, `emptyDB`, `dbSize`.
   * `QQueryAlgorithm` and `runAlg`: alternating adversary unitaries acting only on `A`
     and oracle query unitaries.
   * `compressed_oracle_progress`: Zhandry's general progress lemma
     `normQ (proj Bad (runAlg alg q)) ≤ ∑ k ∈ Finset.range q, δ k`, hence
     `measProb Bad (runAlg alg Q) ≤ (∑ k ∈ Finset.range Q, δ k) ^ 2`.
   * `qrom_rbr_hitting_bound`: `measProb Bad (runAlg alg Q) ≤ C1 * Q ^ 2 * ε_rbr`.
   * `qrom_collision_bound`: `measProb Bad (runAlg alg Q) ≤ c * Q ^ 3 / |D|`.
3. **Concrete Zhandry compressed-oracle unitary (`compressedOracle`)**:
   * Explicit involution `decomp1` on `Option Y → ℂ` swapping `|none⟩` with the uniform
     superposition `|Φ₀⟩ = (1 / √|Y|) ∑_u |some u⟩`, lifted to `decompFiber`.
   * `compressedOracle V := S ∘ O_std ∘ S` on `COState (X × W) X Y`.
   * `isUnitary_compressedOracle`: exact unitarity proved from finite complex sums.
   * `compressedOracle_dbSize_le`: each query increases `dbSize` by at most `1`.
   * `compressedOracle_transition_bound`: exact Zhandry transition-norm theorem
     `‖P_Bad cO P_{¬Bad} ψ‖ ≤ 4 * √ε * ‖ψ‖` derived directly from `Cryptix.CertiFRI.Oracle.FractionLE`.
4. **Unconditional QROM BCS lifting & Protocol `v7` 128-bit PQ instantiation**:
   * `compressed_oracle_bcs_lift`: connects `Cryptix.CertiFRI.Oracle.RbrSound` and digest
     collisions via `compressedOracle` to construct an unconditional
     `QromBcsLiftingModel D` with explicit constants `C1 = 16, C2 = 16`.
   * `v7_compressed_oracle_128bit_pq`: instantiates the unconditional lifting theorem
     on `Cryptix.CertiFRI.P3.Digest64` (`|Digest64| = 2 ^ 512`) at `ε_rbr ≤ (3 / 4) / 2 ^ 261`,
     proving `measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2`
     for all `Q + Nv ≤ 2 ^ 128`.
-/

namespace Cryptix.CertiFRI.Qrom

open scoped BigOperators

/-! ## Part 1: Finite-dimensional quantum state & unitary algebra -/

/-- A pure quantum state over a finite computational basis `S`. -/
abbrev QState (S : Type*) := S → ℂ

/-- Squared `ℓ₂` norm `∑ s, ‖ψ s‖ ^ 2` of a quantum state. -/
noncomputable def sqNorm {S : Type*} [Fintype S] (ψ : QState S) : ℝ :=
  ∑ s : S, ‖ψ s‖ ^ 2

/-- `ℓ₂` norm `√(sqNorm ψ)` of a quantum state. -/
noncomputable def normQ {S : Type*} [Fintype S] (ψ : QState S) : ℝ :=
  Real.sqrt (sqNorm ψ)

/-- A quantum state is normalized when its squared norm is `1`. -/
def IsUnitState {S : Type*} [Fintype S] (ψ : QState S) : Prop :=
  sqNorm ψ = 1

/-- A linear operator on `QState S` is unitary when it preserves `sqNorm`. -/
structure IsUnitary {S : Type*} [Fintype S] (U : QState S → QState S) : Prop where
  map_add : ∀ ψ φ : QState S, U (ψ + φ) = U ψ + U φ
  map_smul : ∀ (c : ℂ) (ψ : QState S), U (c • ψ) = c • U ψ
  preserve_sqNorm : ∀ ψ : QState S, sqNorm (U ψ) = sqNorm ψ

/-- Orthogonal projection onto the computational-basis subspace `{s | P s}`. -/
def proj {S : Type*} (P : S → Prop) [DecidablePred P] (ψ : QState S) : QState S :=
  fun s => if P s then ψ s else 0

/-- Born-rule measurement probability of the basis event `P` on state `ψ`. -/
noncomputable def measProb {S : Type*} [Fintype S] (P : S → Prop) [DecidablePred P]
    (ψ : QState S) : ℝ :=
  sqNorm (proj P ψ)

section ProjAlgebra

variable {S : Type*}

theorem proj_add (P : S → Prop) [DecidablePred P] (ψ φ : QState S) :
    proj P (ψ + φ) = proj P ψ + proj P φ := by
  funext s
  by_cases h : P s <;> simp [proj, h]

theorem proj_add_compl (P : S → Prop) [DecidablePred P] (ψ : QState S) :
    proj P ψ + proj (fun s => ¬ P s) ψ = ψ := by
  funext s
  by_cases h : P s <;> simp [proj, h]

theorem proj_eq_zero_of_disjoint {P : S → Prop} [DecidablePred P] {ψ : QState S}
    (h : ∀ s, ψ s ≠ 0 → ¬ P s) : proj P ψ = 0 := by
  funext s
  by_cases hP : P s
  · simp only [proj, hP, ↓reduceIte, Pi.zero_apply]
    by_contra hne
    exact h s hne hP
  · simp [proj, hP]

end ProjAlgebra

section HilbertLemmas

variable {S : Type*} [Fintype S]

theorem sqNorm_nonneg (ψ : QState S) : 0 ≤ sqNorm ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normQ_nonneg (ψ : QState S) : 0 ≤ normQ ψ :=
  Real.sqrt_nonneg _

theorem normQ_sq (ψ : QState S) : (normQ ψ) ^ 2 = sqNorm ψ :=
  Real.sq_sqrt (sqNorm_nonneg ψ)

theorem sqNorm_zero : sqNorm (0 : QState S) = 0 := by
  simp [sqNorm]

theorem normQ_zero : normQ (0 : QState S) = 0 := by
  simp [normQ, sqNorm_zero]

theorem sqNorm_neg (ψ : QState S) : sqNorm (-ψ) = sqNorm ψ := by
  simp [sqNorm]

theorem normQ_neg (ψ : QState S) : normQ (-ψ) = normQ ψ := by
  simp [normQ, sqNorm_neg]

theorem sqNorm_smul (c : ℂ) (ψ : QState S) : sqNorm (c • ψ) = ‖c‖ ^ 2 * sqNorm ψ := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem normQ_smul (c : ℂ) (ψ : QState S) : normQ (c • ψ) = ‖c‖ * normQ ψ := by
  rw [normQ, sqNorm_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c), normQ]

theorem normQ_eq_one_of_unit {ψ : QState S} (h : IsUnitState ψ) : normQ ψ = 1 := by
  rw [normQ, h, Real.sqrt_one]

theorem IsUnitary.map_zero {U : QState S → QState S} (hU : IsUnitary U) : U 0 = 0 := by
  have h := hU.map_smul 0 0
  simpa using h

theorem IsUnitary.map_neg {U : QState S → QState S} (hU : IsUnitary U) (ψ : QState S) :
    U (-ψ) = -U ψ := by
  have h := hU.map_smul (-1) ψ
  simpa using h

theorem IsUnitary.preserve_normQ {U : QState S → QState S} (hU : IsUnitary U) (ψ : QState S) :
    normQ (U ψ) = normQ ψ := by
  rw [normQ, hU.preserve_sqNorm, normQ]

theorem IsUnitary.preserve_unit {U : QState S → QState S} (hU : IsUnitary U) {ψ : QState S}
    (hψ : IsUnitState ψ) : IsUnitState (U ψ) := by
  rw [IsUnitState, hU.preserve_sqNorm, hψ]

theorem IsUnitary.id : IsUnitary (fun ψ : QState S => ψ) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  preserve_sqNorm _ := rfl

theorem IsUnitary.comp {U V : QState S → QState S} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U ∘ V) where
  map_add ψ φ := by simp [Function.comp, hV.map_add, hU.map_add]
  map_smul c ψ := by simp [Function.comp, hV.map_smul, hU.map_smul]
  preserve_sqNorm ψ := by simp [Function.comp, hU.preserve_sqNorm, hV.preserve_sqNorm]

theorem measProb_nonneg (P : S → Prop) [DecidablePred P] (ψ : QState S) : 0 ≤ measProb P ψ :=
  sqNorm_nonneg _

theorem measProb_eq_normQ_sq (P : S → Prop) [DecidablePred P] (ψ : QState S) :
    measProb P ψ = (normQ (proj P ψ)) ^ 2 :=
  (normQ_sq _).symm

/-- Triangle inequality for the `ℓ₂` quantum state norm `normQ`, proved from Cauchy–Schwarz. -/
theorem normQ_add_le (ψ φ : QState S) : normQ (ψ + φ) ≤ normQ ψ + normQ φ := by
  have hcs : (∑ s : S, ‖ψ s‖ * ‖φ s‖) ^ 2 ≤ sqNorm ψ * sqNorm φ :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => ‖ψ s‖) (fun s => ‖φ s‖)
  have hcross : ∑ s : S, ‖ψ s‖ * ‖φ s‖ ≤ normQ ψ * normQ φ := by
    have hnonneg : 0 ≤ ∑ s : S, ‖ψ s‖ * ‖φ s‖ :=
      Finset.sum_nonneg fun s _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ∑ s : S, ‖ψ s‖ * ‖φ s‖
        = Real.sqrt ((∑ s : S, ‖ψ s‖ * ‖φ s‖) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (sqNorm ψ * sqNorm φ) := Real.sqrt_le_sqrt hcs
      _ = normQ ψ * normQ φ := Real.sqrt_mul (sqNorm_nonneg ψ) (sqNorm φ)
  have hsq : sqNorm (ψ + φ) ≤ (normQ ψ + normQ φ) ^ 2 := by
    have hpt : ∀ s : S, ‖(ψ + φ) s‖ ^ 2 ≤ ‖ψ s‖ ^ 2 + 2 * (‖ψ s‖ * ‖φ s‖) + ‖φ s‖ ^ 2 := by
      intro s
      have htri : ‖ψ s + φ s‖ ≤ ‖ψ s‖ + ‖φ s‖ := norm_add_le _ _
      have hsq_le : ‖ψ s + φ s‖ ^ 2 ≤ (‖ψ s‖ + ‖φ s‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      simpa [Pi.add_apply] using hsq_le.trans_eq (by ring)
    calc sqNorm (ψ + φ)
        ≤ ∑ s : S, (‖ψ s‖ ^ 2 + 2 * (‖ψ s‖ * ‖φ s‖) + ‖φ s‖ ^ 2) :=
          Finset.sum_le_sum fun s _ => hpt s
      _ = sqNorm ψ + 2 * (∑ s : S, ‖ψ s‖ * ‖φ s‖) + sqNorm φ := by
          simp only [sqNorm, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ sqNorm ψ + 2 * (normQ ψ * normQ φ) + sqNorm φ := by linarith
      _ = (normQ ψ) ^ 2 + 2 * (normQ ψ * normQ φ) + (normQ φ) ^ 2 := by
          rw [normQ_sq, normQ_sq]
      _ = (normQ ψ + normQ φ) ^ 2 := by ring
  calc normQ (ψ + φ)
      = Real.sqrt (sqNorm (ψ + φ)) := rfl
    _ ≤ Real.sqrt ((normQ ψ + normQ φ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = normQ ψ + normQ φ := Real.sqrt_sq (add_nonneg (normQ_nonneg ψ) (normQ_nonneg φ))

/-- Subspace projection does not increase `sqNorm`. -/
theorem sqNorm_proj_le (P : S → Prop) [DecidablePred P] (ψ : QState S) :
    sqNorm (proj P ψ) ≤ sqNorm ψ := by
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h : P s <;> simp [proj, h]

/-- Subspace projection does not increase `normQ`. -/
theorem normQ_proj_le (P : S → Prop) [DecidablePred P] (ψ : QState S) :
    normQ (proj P ψ) ≤ normQ ψ :=
  Real.sqrt_le_sqrt (sqNorm_proj_le P ψ)

/-- Monotonicity of Born-rule measurement probability. -/
theorem measProb_mono {P Q : S → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ s, P s → Q s) (ψ : QState S) :
    measProb P ψ ≤ measProb Q ψ := by
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hP : P s
  · simp [proj, hP, hPQ s hP]
  · simp [proj, hP]

/-- Union bound for Born-rule measurement probabilities (exact, with no factor-of-2 loss). -/
theorem measProb_or_le (P Q : S → Prop) [DecidablePred P] [DecidablePred Q] (ψ : QState S) :
    measProb (fun s => P s ∨ Q s) ψ ≤ measProb P ψ + measProb Q ψ := by
  simp only [measProb, sqNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hP : P s <;> by_cases hQ : Q s <;> simp [proj, hP, hQ]

/-- Combined monotonicity and union bound for measurement probabilities, independent of
any `DecidablePred` instance for the disjunction. -/
theorem measProb_le_add_of_imp {P Q R : S → Prop} [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (h : ∀ s, P s → Q s ∨ R s) (ψ : QState S) :
    measProb P ψ ≤ measProb Q ψ + measProb R ψ := by
  simp only [measProb, sqNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hP : P s
  · rcases h s hP with hQ | hR
    · by_cases hR' : R s <;> simp [proj, hP, hQ, hR']
    · by_cases hQ' : Q s <;> simp [proj, hP, hQ', hR]
  · by_cases hQ' : Q s <;> by_cases hR' : R s <;> simp [proj, hP, hQ', hR']

theorem measProb_le_one (P : S → Prop) [DecidablePred P] {ψ : QState S} (hψ : IsUnitState ψ) :
    measProb P ψ ≤ 1 := by
  calc measProb P ψ = sqNorm (proj P ψ) := rfl
    _ ≤ sqNorm ψ := sqNorm_proj_le P ψ
    _ = 1 := hψ

/-- A unitary that commutes with `proj P` preserves `normQ (proj P ψ)`. -/
theorem normQ_proj_comm_unitary {U : QState S → QState S} {P : S → Prop} [DecidablePred P]
    (hU : IsUnitary U) (hcomm : ∀ φ, proj P (U φ) = U (proj P φ)) (ψ : QState S) :
    normQ (proj P (U ψ)) = normQ (proj P ψ) := by
  rw [hcomm, hU.preserve_normQ]

/-- Single-step progress bound at a state `ψ`: for any unitary `U`,
`normQ (proj P (U ψ)) ≤ normQ (proj P ψ) + normQ (proj P (U (proj (¬ P) ψ)))`. -/
theorem normQ_proj_unitary_decomp {U : QState S → QState S} {P : S → Prop} [DecidablePred P]
    (hU : IsUnitary U) (ψ : QState S) :
    normQ (proj P (U ψ)) ≤ normQ (proj P ψ) + normQ (proj P (U (proj (fun s => ¬ P s) ψ))) := by
  have hsplit : proj P (U ψ) =
      proj P (U (proj P ψ)) + proj P (U (proj (fun s => ¬ P s) ψ)) := by
    conv_lhs => rw [← proj_add_compl P ψ]
    rw [hU.map_add, proj_add]
  calc normQ (proj P (U ψ))
      = normQ (proj P (U (proj P ψ)) + proj P (U (proj (fun s => ¬ P s) ψ))) := by rw [hsplit]
    _ ≤ normQ (proj P (U (proj P ψ))) + normQ (proj P (U (proj (fun s => ¬ P s) ψ))) :=
        normQ_add_le _ _
    _ ≤ normQ (U (proj P ψ)) + normQ (proj P (U (proj (fun s => ¬ P s) ψ))) :=
        add_le_add (normQ_proj_le P _) le_rfl
    _ = normQ (proj P ψ) + normQ (proj P (U (proj (fun s => ¬ P s) ψ))) := by
        rw [hU.preserve_normQ]

/-- **Core Hilbert-space unitary step lemma.**
If `U` is unitary and its transition amplitude from `¬ P` into `P` is bounded by `δ`,
then `normQ (proj P (U ψ)) ≤ normQ (proj P ψ) + δ * normQ ψ`. -/
theorem normQ_proj_unitary_step {U : QState S → QState S} {P : S → Prop} [DecidablePred P]
    {δ : ℝ} (hU : IsUnitary U)
    (hδ : ∀ φ : QState S, normQ (proj P (U (proj (fun s => ¬ P s) φ))) ≤ δ * normQ φ)
    (ψ : QState S) :
    normQ (proj P (U ψ)) ≤ normQ (proj P ψ) + δ * normQ ψ :=
  (normQ_proj_unitary_decomp hU ψ).trans (add_le_add le_rfl (hδ ψ))

end HilbertLemmas

/-! ## Part 2: Compressed-oracle state space & `Q`-query progress induction -/

/-- State space of a compressed-oracle quantum adversary:
adversary register `A` paired with a compressed database `X → Option Y`. -/
abbrev COState (A X Y : Type*) := A × (X → Option Y)

/-- The empty compressed database (`none` everywhere). -/
def emptyDB {X Y : Type*} : X → Option Y := fun _ => none

/-- Number of populated (`isSome`) entries in a compressed database. -/
def dbSize {X Y : Type*} [Fintype X] (D : X → Option Y) : ℕ :=
  (Finset.univ.filter fun x : X => (D x).isSome).card

theorem dbSize_emptyDB {X Y : Type*} [Fintype X] :
    dbSize (emptyDB (X := X) (Y := Y)) = 0 := by
  simp [dbSize, emptyDB]

/-- Lift an adversary unitary `UA` on `QState A` to `QState (COState A X Y)` acting
trivially on the database register. -/
def liftAdv {A X Y : Type*} (UA : QState A → QState A)
    (ψ : QState (COState A X Y)) : QState (COState A X Y) :=
  fun s => UA (fun a' => ψ (a', s.2)) s.1

section LiftAdv

variable {A X Y : Type*} [Fintype A] [Fintype X] [DecidableEq X] [Fintype Y]

theorem isUnitary_liftAdv {UA : QState A → QState A} (hUA : IsUnitary UA) :
    IsUnitary (liftAdv (X := X) (Y := Y) UA) where
  map_add ψ φ := by
    funext ⟨a, D⟩
    change UA ((fun a' => ψ (a', D)) + (fun a' => φ (a', D))) a =
      UA (fun a' => ψ (a', D)) a + UA (fun a' => φ (a', D)) a
    rw [hUA.map_add]
    rfl
  map_smul c ψ := by
    funext ⟨a, D⟩
    change UA (c • fun a' => ψ (a', D)) a = c • UA (fun a' => ψ (a', D)) a
    rw [hUA.map_smul]
    rfl
  preserve_sqNorm ψ := by
    simp only [sqNorm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun D _ => ?_
    exact hUA.preserve_sqNorm (fun a => ψ (a, D))

omit [Fintype X] [DecidableEq X] [Fintype Y] in
/-- Lifting an adversary unitary commutes with any database-only projection. -/
theorem proj_db_liftAdv {UA : QState A → QState A} (hUA : IsUnitary UA)
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad] (ψ : QState (COState A X Y)) :
    proj (fun s => Bad s.2) (liftAdv UA ψ) = liftAdv UA (proj (fun s => Bad s.2) ψ) := by
  funext ⟨a, D⟩
  by_cases h : Bad D
  · simp [proj, liftAdv, h]
  · have hzero : (fun a' => proj (fun s : COState A X Y => Bad s.2) ψ (a', D)) = 0 := by
      funext a'
      simp [proj, h]
    change (if Bad D then liftAdv UA ψ (a, D) else 0) =
      UA (fun a' => proj (fun s : COState A X Y => Bad s.2) ψ (a', D)) a
    rw [ite_eq_right h, hzero, hUA.map_zero]
    rfl

/-- An adversary unitary preserves the measurement probability of any database-only event. -/
theorem measProb_db_liftAdv {UA : QState A → QState A} (hUA : IsUnitary UA)
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad] (ψ : QState (COState A X Y)) :
    measProb (fun s => Bad s.2) (liftAdv UA ψ) = measProb (fun s => Bad s.2) ψ := by
  rw [measProb, proj_db_liftAdv hUA, (isUnitary_liftAdv hUA).preserve_sqNorm, measProb]

omit [Fintype X] [DecidableEq X] [Fintype Y] in
/-- An adversary unitary preserves database-only support invariants (such as `dbSize D ≤ k`). -/
theorem liftAdv_preserves_db_support {UA : QState A → QState A} (hUA : IsUnitary UA)
    {Inv : (X → Option Y) → Prop} {ψ : QState (COState A X Y)}
    (hInv : ∀ s, ψ s ≠ 0 → Inv s.2) :
    ∀ s, liftAdv UA ψ s ≠ 0 → Inv s.2 := by
  rintro ⟨a, D⟩ hne
  by_contra hnot
  have hzero : (fun a' => ψ (a', D)) = 0 := by
    funext a'
    by_contra hne'
    exact hnot (hInv (a', D) hne')
  apply hne
  change UA (fun a' => ψ (a', D)) a = 0
  rw [hzero, hUA.map_zero]
  rfl

end LiftAdv

/-- A `Q`-query quantum algorithm interacting with a compressed oracle:
an initial normalized state supported on `emptyDB`, alternating adversary unitaries
acting only on `A`, and oracle query unitaries on `COState A X Y`. -/
structure QQueryAlgorithm (A X Y : Type*) [Fintype A] [Fintype X] [DecidableEq X] [Fintype Y] where
  init : QState (COState A X Y)
  hInitUnit : IsUnitState init
  hInitEmpty : ∀ s, init s ≠ 0 → s.2 = emptyDB
  advU : ℕ → (QState A → QState A)
  hAdvU : ∀ k, IsUnitary (advU k)
  oracleU : ℕ → (QState (COState A X Y) → QState (COState A X Y))
  hOracleU : ∀ k, IsUnitary (oracleU k)

/-- State of `alg` after `q` oracle queries. -/
def runAlg {A X Y : Type*} [Fintype A] [Fintype X] [DecidableEq X] [Fintype Y]
    (alg : QQueryAlgorithm A X Y) : ℕ → QState (COState A X Y)
  | 0 => alg.init
  | q + 1 => alg.oracleU q (liftAdv (alg.advU q) (runAlg alg q))

section ProgressLemmas

variable {A X Y : Type*} [Fintype A] [Fintype X] [DecidableEq X] [Fintype Y]

/-- Every intermediate state of `runAlg` is a unit state. -/
theorem runAlg_unit (alg : QQueryAlgorithm A X Y) :
    ∀ q : ℕ, IsUnitState (runAlg alg q)
  | 0 => alg.hInitUnit
  | q + 1 =>
    (alg.hOracleU q).preserve_unit ((isUnitary_liftAdv (alg.hAdvU q)).preserve_unit (runAlg_unit alg q))

/-- **Zhandry's General Progress Lemma (`compressed_oracle_progress`).**
By induction on `q ≤ Q`, if `Bad` does not hold on `emptyDB` and query `k` has
transition amplitude into `Bad` bounded by `δ k`, then
`normQ (proj Bad (runAlg alg q)) ≤ ∑ k ∈ Finset.range q, δ k`. -/
theorem compressed_oracle_progress (alg : QQueryAlgorithm A X Y)
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    (hEmpty : ¬ Bad emptyDB)
    (δ : ℕ → ℝ) (Q : ℕ)
    (hStep : ∀ k < Q,
      normQ (proj (fun s => Bad s.2)
        (alg.oracleU k (proj (fun s => ¬ Bad s.2) (liftAdv (alg.advU k) (runAlg alg k))))) ≤
        δ k * normQ (liftAdv (alg.advU k) (runAlg alg k))) :
    ∀ q ≤ Q, normQ (proj (fun s => Bad s.2) (runAlg alg q)) ≤ ∑ k ∈ Finset.range q, δ k := by
  intro q hq
  induction q with
  | zero =>
    have hproj0 : proj (fun s : COState A X Y => Bad s.2) alg.init = 0 :=
      proj_eq_zero_of_disjoint fun s hs => by rw [alg.hInitEmpty s hs]; exact hEmpty
    simp [runAlg, hproj0, normQ_zero]
  | succ q ih =>
    have hq_lt : q < Q := hq
    have hq_le : q ≤ Q := Nat.le_of_succ_le hq
    set ψq := liftAdv (alg.advU q) (runAlg alg q)
    have hψq_unit : IsUnitState ψq :=
      (isUnitary_liftAdv (alg.hAdvU q)).preserve_unit (runAlg_unit alg q)
    have hψq_norm : normQ ψq = 1 := normQ_eq_one_of_unit hψq_unit
    have hcomm : normQ (proj (fun s => Bad s.2) ψq) =
        normQ (proj (fun s => Bad s.2) (runAlg alg q)) :=
      normQ_proj_comm_unitary (isUnitary_liftAdv (alg.hAdvU q))
        (proj_db_liftAdv (alg.hAdvU q) Bad) (runAlg alg q)
    calc normQ (proj (fun s => Bad s.2) (runAlg alg (q + 1)))
        = normQ (proj (fun s => Bad s.2) (alg.oracleU q ψq)) := rfl
      _ ≤ normQ (proj (fun s => Bad s.2) ψq) +
            normQ (proj (fun s => Bad s.2) (alg.oracleU q (proj (fun s => ¬ Bad s.2) ψq))) :=
          normQ_proj_unitary_decomp (alg.hOracleU q) ψq
      _ ≤ normQ (proj (fun s => Bad s.2) ψq) + δ q * normQ ψq :=
          add_le_add le_rfl (hStep q hq_lt)
      _ = normQ (proj (fun s => Bad s.2) (runAlg alg q)) + δ q := by
          rw [hcomm, hψq_norm, mul_one]
      _ ≤ (∑ k ∈ Finset.range q, δ k) + δ q := add_le_add (ih hq_le) le_rfl
      _ = ∑ k ∈ Finset.range (q + 1), δ k := (Finset.sum_range_succ δ q).symm

/-- Probability form of Zhandry's general progress lemma:
`measProb Bad (runAlg alg Q) ≤ (∑ k ∈ Finset.range Q, δ k) ^ 2`. -/
theorem compressed_oracle_progress_prob (alg : QQueryAlgorithm A X Y)
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    (hEmpty : ¬ Bad emptyDB)
    (δ : ℕ → ℝ) (Q : ℕ)
    (hStep : ∀ k < Q,
      normQ (proj (fun s => Bad s.2)
        (alg.oracleU k (proj (fun s => ¬ Bad s.2) (liftAdv (alg.advU k) (runAlg alg k))))) ≤
        δ k * normQ (liftAdv (alg.advU k) (runAlg alg k))) :
    measProb (fun s => Bad s.2) (runAlg alg Q) ≤ (∑ k ∈ Finset.range Q, δ k) ^ 2 := by
  rw [measProb_eq_normQ_sq]
  exact pow_le_pow_left₀ (normQ_nonneg _)
    (compressed_oracle_progress alg Bad hEmpty δ Q hStep Q le_rfl) 2

/-- **Zhandry's Quantum RBR Hitting Bound (`qrom_rbr_hitting_bound`).**
When every compressed-oracle query has fresh-hit amplitude `δ k ≤ √(C1 * ε_rbr)`,
after `Q` queries `measProb Bad (runAlg alg Q) ≤ C1 * Q ^ 2 * ε_rbr`. -/
theorem qrom_rbr_hitting_bound (alg : QQueryAlgorithm A X Y)
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    (hEmpty : ¬ Bad emptyDB)
    {C1 ε_rbr : ℝ} (hC1 : 0 ≤ C1) (hε : 0 ≤ ε_rbr) (Q : ℕ)
    (hStep : ∀ k < Q,
      normQ (proj (fun s => Bad s.2)
        (alg.oracleU k (proj (fun s => ¬ Bad s.2) (liftAdv (alg.advU k) (runAlg alg k))))) ≤
        Real.sqrt (C1 * ε_rbr) * normQ (liftAdv (alg.advU k) (runAlg alg k))) :
    measProb (fun s => Bad s.2) (runAlg alg Q) ≤ C1 * (Q : ℝ) ^ 2 * ε_rbr := by
  have hprog := compressed_oracle_progress_prob alg Bad hEmpty
    (fun _ => Real.sqrt (C1 * ε_rbr)) Q hStep
  have hsum : (∑ _k ∈ Finset.range Q, Real.sqrt (C1 * ε_rbr)) ^ 2 = C1 * (Q : ℝ) ^ 2 * ε_rbr := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (mul_nonneg hC1 hε)]
    ring
  exact hprog.trans_eq hsum

/-- Elementary sum identity `∑ k < Q, (k + 1 : ℝ) = Q * (Q + 1) / 2`. -/
private theorem sum_range_succ_cast (Q : ℕ) :
    ∑ k ∈ Finset.range Q, ((k + 1 : ℕ) : ℝ) = (Q : ℝ) * ((Q : ℝ) + 1) / 2 := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Cauchy–Schwarz bound for BHT collision sums:
`(∑ k < Q, √(c * (k + 1) / Ycard)) ^ 2 ≤ c * Q ^ 3 / Ycard`. -/
theorem sum_sqrt_succ_sq_le {c Ycard : ℝ} (hc : 0 ≤ c) (hY : 0 < Ycard) (Q : ℕ) :
    (∑ k ∈ Finset.range Q, Real.sqrt (c * ((k + 1 : ℕ) : ℝ) / Ycard)) ^ 2 ≤
      c * (Q : ℝ) ^ 3 / Ycard := by
  cases Q with
  | zero => simp
  | succ Q' =>
    set Q := Q' + 1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range Q)
      (fun _ => (1 : ℝ)) (fun k => Real.sqrt (c * ((k + 1 : ℕ) : ℝ) / Ycard))
    have hlhs : (∑ k ∈ Finset.range Q, (1 : ℝ) * Real.sqrt (c * ((k + 1 : ℕ) : ℝ) / Ycard)) =
        ∑ k ∈ Finset.range Q, Real.sqrt (c * ((k + 1 : ℕ) : ℝ) / Ycard) := by
      simp
    have hrhs1 : (∑ _k ∈ Finset.range Q, (1 : ℝ) ^ 2) = (Q : ℝ) := by
      simp
    have hrhs2 : (∑ k ∈ Finset.range Q, (Real.sqrt (c * ((k + 1 : ℕ) : ℝ) / Ycard)) ^ 2) =
        (c / Ycard) * ((Q : ℝ) * ((Q : ℝ) + 1) / 2) := by
      have hsq : ∀ k ∈ Finset.range Q,
          (Real.sqrt (c * ((k + 1 : ℕ) : ℝ) / Ycard)) ^ 2 =
            (c / Ycard) * ((k + 1 : ℕ) : ℝ) := by
        intro k _
        rw [Real.sq_sqrt (by positivity)]
        ring
      rw [Finset.sum_congr rfl hsq, ← Finset.mul_sum, sum_range_succ_cast]
    rw [hlhs, hrhs1, hrhs2] at hcs
    have hQge1 : (1 : ℝ) ≤ (Q : ℝ) := by
      have : 1 ≤ Q := Nat.succ_pos Q'
      exact_mod_cast this
    have hquad : (Q : ℝ) * ((Q : ℝ) + 1) / 2 ≤ (Q : ℝ) ^ 2 := by nlinarith
    calc (∑ k ∈ Finset.range Q, Real.sqrt (c * ((k + 1 : ℕ) : ℝ) / Ycard)) ^ 2
        ≤ (Q : ℝ) * ((c / Ycard) * ((Q : ℝ) * ((Q : ℝ) + 1) / 2)) := hcs
      _ ≤ (Q : ℝ) * ((c / Ycard) * (Q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hquad (div_nonneg hc hY.le)) (Nat.cast_nonneg Q)
      _ = c * (Q : ℝ) ^ 3 / Ycard := by ring

/-- **Zhandry's BHT QROM Collision Bound (`qrom_collision_bound`).**
When query `k` has collision amplitude `δ k ≤ √(c * (k + 1) / |D|)`, after `Q` queries
`measProb Bad (runAlg alg Q) ≤ c * Q ^ 3 / |D|`. -/
theorem qrom_collision_bound (alg : QQueryAlgorithm A X Y)
    {D : Type*} [Fintype D] [Nonempty D]
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    (hEmpty : ¬ Bad emptyDB)
    {c : ℝ} (hc : 0 ≤ c) (Q : ℕ)
    (hStep : ∀ k < Q,
      normQ (proj (fun s => Bad s.2)
        (alg.oracleU k (proj (fun s => ¬ Bad s.2) (liftAdv (alg.advU k) (runAlg alg k))))) ≤
        Real.sqrt (c * ((k + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ)) *
          normQ (liftAdv (alg.advU k) (runAlg alg k))) :
    measProb (fun s => Bad s.2) (runAlg alg Q) ≤
      c * (Q : ℝ) ^ 3 / (Fintype.card D : ℝ) := by
  have hprog := compressed_oracle_progress_prob alg Bad hEmpty
    (fun k => Real.sqrt (c * ((k + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ))) Q hStep
  have hDpos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact hprog.trans (sum_sqrt_succ_sq_le hc hDpos Q)

end ProgressLemmas

/-! ## Part 3: Concrete Zhandry compressed-oracle unitary & exact transition-norm theorem -/

/-- Fiber predicate selecting `some u` satisfying `B u` (and rejecting `none`). -/
def fiberBad {W Y : Type*} (B : Y → Prop) : W × Option Y → Prop
  | ⟨_, none⟩ => False
  | ⟨_, some u⟩ => B u

instance instDecidablePredFiberBad {W Y : Type*} (B : Y → Prop) [DecidablePred B] :
    DecidablePred (fiberBad (W := W) B)
  | ⟨_, none⟩ => isFalse id
  | ⟨_, some u⟩ => inferInstanceAs (Decidable (B u))

section ConcreteCompressedOracle

variable {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]

/-- Single-entry decompression/compression involution `S` on `Option Y → ℂ`:
swaps `|none⟩` with the uniform superposition `|Φ₀⟩ = (1 / √|Y|) ∑ u, |some u⟩`
and acts as the identity on the orthogonal complement inside `span{|some u⟩}`. -/
noncomputable def decomp1 (f : QState (Option Y)) : QState (Option Y)
  | none => (((1 / Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) * ∑ u : Y, f (some u)
  | some u =>
      f (some u)
        - (((1 / (Fintype.card Y : ℝ)) : ℝ) : ℂ) * (∑ v : Y, f (some v))
        + (((1 / Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) * f none

/-- Auxiliary complex identity: `‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * star w).re`. -/
private theorem norm_add_sq_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * star w).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Auxiliary complex identity: `‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re`. -/
private theorem norm_sub_sq_complex (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- `decomp1` is an exact unitary operator on `QState (Option Y)`. -/
theorem isUnitary_decomp1 : IsUnitary (decomp1 (Y := Y)) where
  map_add f g := by
    funext o
    cases o with
    | none =>
      simp only [decomp1, Pi.add_apply, Finset.sum_add_distrib, mul_add]
    | some u =>
      simp only [decomp1, Pi.add_apply, Finset.sum_add_distrib, mul_add]
      ring
  map_smul c f := by
    funext o
    cases o with
    | none =>
      simp only [decomp1, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    | some u =>
      simp only [decomp1, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
  preserve_sqNorm f := by
    set N : ℝ := (Fintype.card Y : ℝ)
    have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hNne : N ≠ 0 := hNpos.ne'
    have hsqNpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    set Ssum : ℂ := ∑ u : Y, f (some u)
    set μ : ℂ := (((1 / N) : ℝ) : ℂ) * Ssum
    set c : ℂ := (((1 / Real.sqrt N) : ℝ) : ℂ) * f none
    have hsum_zero : ∑ u : Y, (f (some u) - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hNcast : ((Fintype.card Y : ℕ) : ℂ) = (N : ℂ) := by simp [N]
      rw [hNcast]
      have hmul : (N : ℂ) * (((1 / N) : ℝ) : ℂ) = 1 := by
        norm_cast
        field_simp
      calc Ssum - (N : ℂ) * μ = Ssum - ((N : ℂ) * (((1 / N) : ℝ) : ℂ)) * Ssum := by
            simp only [μ, mul_assoc]
        _ = 0 := by rw [hmul, one_mul, sub_self]
    have hsum_cross : ∑ u : Y, ((f (some u) - μ) * star c).re = 0 := by
      rw [← Complex.re_sum, ← Finset.sum_mul, hsum_zero, zero_mul, Complex.zero_re]
    have hnorm_c : ‖c‖ ^ 2 = ‖f none‖ ^ 2 / N := by
      rw [show c = (((1 / Real.sqrt N) : ℝ) : ℂ) * f none from rfl, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsqNpos), mul_pow, div_pow, one_pow,
        Real.sq_sqrt hNpos.le]
      ring
    have hnorm_none : ‖decomp1 f none‖ ^ 2 = N * ‖μ‖ ^ 2 := by
      have h1 : ‖decomp1 f none‖ ^ 2 = ‖Ssum‖ ^ 2 / N := by
        change ‖(((1 / Real.sqrt N) : ℝ) : ℂ) * Ssum‖ ^ 2 = ‖Ssum‖ ^ 2 / N
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsqNpos),
          mul_pow, div_pow, one_pow, Real.sq_sqrt hNpos.le]
        ring
      have h2 : ‖μ‖ ^ 2 = ‖Ssum‖ ^ 2 / N ^ 2 := by
        rw [show μ = (((1 / N) : ℝ) : ℂ) * Ssum from rfl, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (div_pos one_pos hNpos), mul_pow, div_pow, one_pow]
        ring
      rw [h1, h2]
      field_simp
    have hSsum_eq : Ssum = (N : ℂ) * μ := by
      have hmul : (N : ℂ) * (((1 / N) : ℝ) : ℂ) = 1 := by
        norm_cast
        field_simp
      calc Ssum = 1 * Ssum := (one_mul _).symm
        _ = ((N : ℂ) * (((1 / N) : ℝ) : ℂ)) * Ssum := by rw [hmul]
        _ = (N : ℂ) * μ := by simp only [μ, mul_assoc]
    have hre_Sμ : (Ssum * star μ).re = N * ‖μ‖ ^ 2 := by
      rw [hSsum_eq, mul_assoc, Complex.re_ofReal_mul]
      congr 1
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
    have hsum_sub : ∑ u : Y, ‖f (some u) - μ‖ ^ 2 =
        (∑ u : Y, ‖f (some u)‖ ^ 2) - N * ‖μ‖ ^ 2 := by
      have hstep : ∀ u : Y, ‖f (some u) - μ‖ ^ 2 =
          ‖f (some u)‖ ^ 2 + ‖μ‖ ^ 2 - 2 * (f (some u) * star μ).re := fun u =>
        norm_sub_sq_complex (f (some u)) μ
      simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Complex.re_sum, ← Finset.sum_mul]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (∑ u : Y, ‖f (some u)‖ ^ 2) + N * ‖μ‖ ^ 2 - 2 * (Ssum * star μ).re = _
      rw [hre_Sμ]
      ring
    have hsum_some : ∑ u : Y, ‖decomp1 f (some u)‖ ^ 2 =
        (∑ u : Y, ‖f (some u)‖ ^ 2) - N * ‖μ‖ ^ 2 + ‖f none‖ ^ 2 := by
      have hstep : ∀ u : Y, ‖decomp1 f (some u)‖ ^ 2 =
          ‖f (some u) - μ‖ ^ 2 + ‖c‖ ^ 2 + 2 * ((f (some u) - μ) * star c).re := fun u => by
        change ‖(f (some u) - μ) + c‖ ^ 2 = _
        exact norm_add_sq_complex (f (some u) - μ) c
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_cross, mul_zero, add_zero, hsum_sub, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      change (∑ u : Y, ‖f (some u)‖ ^ 2) - N * ‖μ‖ ^ 2 + N * ‖c‖ ^ 2 = _
      rw [hnorm_c, mul_div_cancel₀ _ hNne]
    simp only [sqNorm, Fintype.sum_option]
    rw [hnorm_none, hsum_some]
    ring

/-- Fiberwise decompression/compression unitary on `W × Option Y`. -/
noncomputable def decompFiber (f : QState (W × Option Y)) : QState (W × Option Y) :=
  fun p => decomp1 (fun o => f (p.1, o)) p.2

theorem isUnitary_decompFiber : IsUnitary (decompFiber (W := W) (Y := Y)) where
  map_add f g := by
    funext ⟨w, o⟩
    change decomp1 ((fun o' => f (w, o')) + (fun o' => g (w, o'))) o =
      decomp1 (fun o' => f (w, o')) o + decomp1 (fun o' => g (w, o')) o
    rw [isUnitary_decomp1.map_add]
    rfl
  map_smul c f := by
    funext ⟨w, o⟩
    change decomp1 (c • fun o' => f (w, o')) o = c • decomp1 (fun o' => f (w, o')) o
    rw [isUnitary_decomp1.map_smul]
    rfl
  preserve_sqNorm f := by
    simp only [sqNorm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact isUnitary_decomp1.preserve_sqNorm (fun o => f (w, o))

/-- Standard oracle unitary on a single fiber `W × Option Y`: acts trivially on `none`,
and applies the query-answer unitary `Vx u` on `W` when the database holds `some u`. -/
def stdOracleFiber (Vx : Y → QState W → QState W) (f : QState (W × Option Y)) :
    QState (W × Option Y)
  | ⟨w, none⟩ => f (w, none)
  | ⟨w, some u⟩ => Vx u (fun w' => f (w', some u)) w

omit [Nonempty Y] in
theorem isUnitary_stdOracleFiber {Vx : Y → QState W → QState W}
    (hVx : ∀ u : Y, IsUnitary (Vx u)) :
    IsUnitary (stdOracleFiber Vx) where
  map_add f g := by
    funext ⟨w, o⟩
    cases o with
    | none => rfl
    | some u =>
      change Vx u ((fun w' => f (w', some u)) + (fun w' => g (w', some u))) w =
        Vx u (fun w' => f (w', some u)) w + Vx u (fun w' => g (w', some u)) w
      rw [(hVx u).map_add]
      rfl
  map_smul c f := by
    funext ⟨w, o⟩
    cases o with
    | none => rfl
    | some u =>
      change Vx u (c • fun w' => f (w', some u)) w = c • Vx u (fun w' => f (w', some u)) w
      rw [(hVx u).map_smul]
      rfl
  preserve_sqNorm f := by
    simp only [sqNorm, Fintype.sum_prod_type_right, Fintype.sum_option]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (hVx u).preserve_sqNorm (fun w => f (w, some u))

/-- Concrete Zhandry compressed oracle unitary `S ∘ O_std ∘ S` on a single fiber `W × Option Y`. -/
noncomputable def compressedOracleFiber (Vx : Y → QState W → QState W) :
    QState (W × Option Y) → QState (W × Option Y) :=
  decompFiber ∘ stdOracleFiber Vx ∘ decompFiber

theorem isUnitary_compressedOracleFiber {Vx : Y → QState W → QState W}
    (hVx : ∀ u : Y, IsUnitary (Vx u)) :
    IsUnitary (compressedOracleFiber Vx) :=
  isUnitary_decompFiber.comp ((isUnitary_stdOracleFiber hVx).comp isUnitary_decompFiber)

/-- Average over `some u` satisfies `sqNorm (avg φ) ≤ (1 / |Y|) * sqNorm φ`. -/
private theorem sqNorm_avg_le (φ : QState (W × Option Y)) :
    sqNorm (fun w : W => (((1 / (Fintype.card Y : ℝ)) : ℝ) : ℂ) * ∑ u : Y, φ (w, some u)) ≤
      (1 / (Fintype.card Y : ℝ)) * sqNorm φ := by
  set N : ℝ := (Fintype.card Y : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ w : W,
      ‖(((1 / N) : ℝ) : ℂ) * ∑ u : Y, φ (w, some u)‖ ^ 2 ≤
        (1 / N) * ∑ u : Y, ‖φ (w, some u)‖ ^ 2 := by
    intro w
    have hnorm : ‖(((1 / N) : ℝ) : ℂ) * ∑ u : Y, φ (w, some u)‖ ^ 2 =
        (1 / N ^ 2) * ‖∑ u : Y, φ (w, some u)‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hNpos),
        mul_pow, div_pow, one_pow]
    have htri : ‖∑ u : Y, φ (w, some u)‖ ^ 2 ≤ (∑ u : Y, ‖φ (w, some u)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ _) 2
    have hcs : (∑ u : Y, ‖φ (w, some u)‖) ^ 2 ≤ N * ∑ u : Y, ‖φ (w, some u)‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Y => (1 : ℝ))
        (fun u : Y => ‖φ (w, some u)‖)
      simpa [N] using h
    calc ‖(((1 / N) : ℝ) : ℂ) * ∑ u : Y, φ (w, some u)‖ ^ 2
        = (1 / N ^ 2) * ‖∑ u : Y, φ (w, some u)‖ ^ 2 := hnorm
      _ ≤ (1 / N ^ 2) * (N * ∑ u : Y, ‖φ (w, some u)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (htri.trans hcs) (by positivity)
      _ = (1 / N) * ∑ u : Y, ‖φ (w, some u)‖ ^ 2 := by field_simp
  calc sqNorm (fun w : W => (((1 / N) : ℝ) : ℂ) * ∑ u : Y, φ (w, some u))
      ≤ ∑ w : W, (1 / N) * ∑ u : Y, ‖φ (w, some u)‖ ^ 2 := Finset.sum_le_sum fun w _ => hpt w
    _ = (1 / N) * ∑ w : W, ∑ u : Y, ‖φ (w, some u)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / N) * ∑ w : W, (‖φ (w, none)‖ ^ 2 + ∑ u : Y, ‖φ (w, some u)‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum fun w _ => le_add_of_nonneg_left (sq_nonneg _)
    _ = (1 / N) * sqNorm φ := by
        simp only [sqNorm, Fintype.sum_prod_type, Fintype.sum_option]

/-- **Fiberwise Zhandry Transition-Norm Theorem.**
If `B : Y → Prop` has fraction at most `ε` (`FractionLE B ε`) and `f` vanishes on
`some b` for all `b` satisfying `B`, then applying `compressedOracleFiber Vx` to `f`
places norm at most `4 * √ε * normQ f` into `fiberBad B`. -/
theorem compressedOracleFiber_transition_bound {Vx : Y → QState W → QState W}
    (hVx : ∀ u : Y, IsUnitary (Vx u))
    {B : Y → Prop} [DecidablePred B] {ε : ℝ}
    (hB : Cryptix.CertiFRI.Oracle.FractionLE B ε)
    (f : QState (W × Option Y))
    (hf : ∀ w u, B u → f (w, some u) = 0) :
    normQ (proj (fiberBad B) (compressedOracleFiber Vx f)) ≤ 4 * Real.sqrt ε * normQ f := by
  set N : ℝ := (Fintype.card Y : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hε0 : 0 ≤ ε := hB.nonneg
  have hcardB : ((Finset.univ.filter B).card : ℝ) ≤ ε * N := hB.card_filter_le
  set g := decompFiber f
  set h := stdOracleFiber Vx g
  set k := decompFiber h
  have hsq_h : sqNorm h = sqNorm f := by
    rw [show h = stdOracleFiber Vx (decompFiber f) from rfl,
      (isUnitary_stdOracleFiber hVx).preserve_sqNorm, isUnitary_decompFiber.preserve_sqNorm]
  set μf : QState W := fun w => (((1 / N) : ℝ) : ℂ) * ∑ u : Y, f (w, some u)
  set f0 : QState W := fun w => (((1 / Real.sqrt N) : ℝ) : ℂ) * f (w, none)
  set μh : QState W := fun w => (((1 / N) : ℝ) : ℂ) * ∑ u : Y, h (w, some u)
  set h0 : QState W := fun w => (((1 / Real.sqrt N) : ℝ) : ℂ) * h (w, none)
  let v1 : QState (W × Option Y) := fun p => match p.2 with
    | none => 0
    | some b => if B b then -(Vx b μf p.1) else 0
  let v2 : QState (W × Option Y) := fun p => match p.2 with
    | none => 0
    | some b => if B b then Vx b f0 p.1 else 0
  let v3 : QState (W × Option Y) := fun p => match p.2 with
    | none => 0
    | some b => if B b then -μh p.1 else 0
  let v4 : QState (W × Option Y) := fun p => match p.2 with
    | none => 0
    | some b => if B b then h0 p.1 else 0
  have hdecomp : proj (fiberBad B) k = ((v1 + v2) + v3) + v4 := by
    funext ⟨w, o⟩
    cases o with
    | none =>
      simp [proj, fiberBad, v1, v2, v3, v4]
    | some b =>
      by_cases hBb : B b
      · have hgb : (fun w' => g (w', some b)) = (-μf) + f0 := by
          funext w'
          simp only [g, decompFiber, decomp1, hf w' b hBb, zero_sub, Pi.add_apply, Pi.neg_apply,
            μf, f0, N]
        have hhb : h (w, some b) = -(Vx b μf w) + Vx b f0 w := by
          simp only [h, stdOracleFiber, hgb, (hVx b).map_add, (hVx b).map_neg, Pi.add_apply,
            Pi.neg_apply]
        simp only [proj, fiberBad, hBb, ↓reduceIte, Pi.add_apply, v1, v2, v3, v4]
        change h (w, some b) - μh w + h0 w = _
        rw [hhb]
        ring
      · simp [proj, fiberBad, hBb, v1, v2, v3, v4]
  have hsq_family : ∀ (F : Y → QState W) (M : ℝ),
      (∀ b, B b → sqNorm (F b) ≤ M) → 0 ≤ M →
      sqNorm (fun p : W × Option Y => match p.2 with | none => 0 | some b => if B b then F b p.1 else 0) ≤
        ((Finset.univ.filter B).card : ℝ) * M := by
    intro F M hFM hM0
    simp only [sqNorm, Fintype.sum_prod_type_right, Fintype.sum_option, norm_zero,
      zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
    have hinner : ∀ b : Y, (∑ w : W, ‖if B b then F b w else 0‖ ^ 2) ≤ if B b then M else 0 := by
      intro b
      by_cases hb : B b
      · simpa [hb, sqNorm] using hFM b hb
      · simp [hb]
    calc ∑ b : Y, ∑ w : W, ‖if B b then F b w else 0‖ ^ 2
        ≤ ∑ b : Y, (if B b then M else 0) := Finset.sum_le_sum fun b _ => hinner b
      _ = ((Finset.univ.filter B).card : ℝ) * M := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h_μf : sqNorm μf ≤ (1 / N) * sqNorm f := sqNorm_avg_le f
  have h_μh : sqNorm μh ≤ (1 / N) * sqNorm f := by
    rw [← hsq_h]; exact sqNorm_avg_le h
  have h_f0 : sqNorm f0 ≤ (1 / N) * sqNorm f := by
    have h1 : sqNorm f0 = (1 / N) * ∑ w : W, ‖f (w, none)‖ ^ 2 := by
      have hterm : ∀ w : W, ‖f0 w‖ ^ 2 = (1 / N) * ‖f (w, none)‖ ^ 2 := by
        intro w
        change ‖(((1 / Real.sqrt N) : ℝ) : ℂ) * f (w, none)‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hNpos)), mul_pow, div_pow, one_pow,
          Real.sq_sqrt hNpos.le]
      simp only [sqNorm, hterm, Finset.mul_sum]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [sqNorm, Fintype.sum_prod_type, Fintype.sum_option]
    exact Finset.sum_le_sum fun w _ => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h_h0 : sqNorm h0 ≤ (1 / N) * sqNorm f := by
    rw [← hsq_h]
    have h1 : sqNorm h0 = (1 / N) * ∑ w : W, ‖h (w, none)‖ ^ 2 := by
      have hterm : ∀ w : W, ‖h0 w‖ ^ 2 = (1 / N) * ‖h (w, none)‖ ^ 2 := by
        intro w
        change ‖(((1 / Real.sqrt N) : ℝ) : ℂ) * h (w, none)‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hNpos)), mul_pow, div_pow, one_pow,
          Real.sq_sqrt hNpos.le]
      simp only [sqNorm, hterm, Finset.mul_sum]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [sqNorm, Fintype.sum_prod_type, Fintype.sum_option]
    exact Finset.sum_le_sum fun w _ => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hM0 : 0 ≤ (1 / N) * sqNorm f := mul_nonneg (by positivity) (sqNorm_nonneg f)
  have hBN_le : ((Finset.univ.filter B).card : ℝ) * ((1 / N) * sqNorm f) ≤ ε * sqNorm f := by
    calc ((Finset.univ.filter B).card : ℝ) * ((1 / N) * sqNorm f)
        ≤ (ε * N) * ((1 / N) * sqNorm f) := mul_le_mul_of_nonneg_right hcardB hM0
      _ = ε * sqNorm f := by field_simp [hNpos.ne']
  have hv1 : normQ v1 ≤ Real.sqrt ε * normQ f := by
    have hsq : sqNorm v1 ≤ ε * sqNorm f :=
      (hsq_family (fun b => -(Vx b μf)) ((1 / N) * sqNorm f) (fun b _ => by
        rw [sqNorm_neg, (hVx b).preserve_sqNorm]; exact h_μf) hM0).trans hBN_le
    calc normQ v1 = Real.sqrt (sqNorm v1) := rfl
      _ ≤ Real.sqrt (ε * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ε * normQ f := Real.sqrt_mul hε0 _
  have hv2 : normQ v2 ≤ Real.sqrt ε * normQ f := by
    have hsq : sqNorm v2 ≤ ε * sqNorm f :=
      (hsq_family (fun b => Vx b f0) ((1 / N) * sqNorm f) (fun b _ => by
        rw [(hVx b).preserve_sqNorm]; exact h_f0) hM0).trans hBN_le
    calc normQ v2 = Real.sqrt (sqNorm v2) := rfl
      _ ≤ Real.sqrt (ε * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ε * normQ f := Real.sqrt_mul hε0 _
  have hv3 : normQ v3 ≤ Real.sqrt ε * normQ f := by
    have hsq : sqNorm v3 ≤ ε * sqNorm f :=
      (hsq_family (fun _ => -μh) ((1 / N) * sqNorm f) (fun _ _ => by
        rw [sqNorm_neg]; exact h_μh) hM0).trans hBN_le
    calc normQ v3 = Real.sqrt (sqNorm v3) := rfl
      _ ≤ Real.sqrt (ε * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ε * normQ f := Real.sqrt_mul hε0 _
  have hv4 : normQ v4 ≤ Real.sqrt ε * normQ f := by
    have hsq : sqNorm v4 ≤ ε * sqNorm f :=
      (hsq_family (fun _ => h0) ((1 / N) * sqNorm f) (fun _ _ => h_h0) hM0).trans hBN_le
    calc normQ v4 = Real.sqrt (sqNorm v4) := rfl
      _ ≤ Real.sqrt (ε * sqNorm f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ε * normQ f := Real.sqrt_mul hε0 _
  change normQ (proj (fiberBad B) k) ≤ _
  rw [hdecomp]
  have htri1 := normQ_add_le ((v1 + v2) + v3) v4
  have htri2 := normQ_add_le (v1 + v2) v3
  have htri3 := normQ_add_le v1 v2
  linarith

/-- Fiber decomposition equivalence of `COState (X × W) X Y` by query input `x` and
remaining database entries `D_rest` outside `x`. -/
def coFiberEquiv (X W Y : Type*) [DecidableEq X] :
    COState (X × W) X Y ≃
      (Σ x : X, ({x' : X // x' ≠ x} → Option Y) × (W × Option Y)) where
  toFun s := ⟨s.1.1, fun x' => s.2 x'.1, s.1.2, s.2 s.1.1⟩
  invFun p := ⟨⟨p.1, p.2.2.1⟩, fun x' => if h : x' = p.1 then p.2.2.2 else p.2.1 ⟨x', h⟩⟩
  left_inv := by
    rintro ⟨⟨x, w⟩, D⟩
    ext <;> simp
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv := by
    rintro ⟨x, D_rest, w, o⟩
    refine Sigma.ext rfl ?_
    simp only [heq_eq_eq, Prod.mk.injEq, true_and]
    constructor
    · funext ⟨x', hx'⟩
      simp [hx']
    · simp

/-- Extend a partial database `D_rest` outside `x` with value `o` at `x`. -/
def extendDB (x : X) (D_rest : {x' : X // x' ≠ x} → Option Y) (o : Option Y) : X → Option Y :=
  fun x' => if h : x' = x then o else D_rest ⟨x', h⟩

omit [Fintype X] [Fintype W] [Fintype Y] [Nonempty Y] in
theorem extendDB_self (x : X) (D_rest : {x' : X // x' ≠ x} → Option Y) (o : Option Y) :
    extendDB x D_rest o x = o := by
  simp [extendDB]

omit [Fintype X] [Fintype W] [Fintype Y] [Nonempty Y] in
theorem update_extendDB (x : X) (D_rest : {x' : X // x' ≠ x} → Option Y) (o o' : Option Y) :
    Function.update (extendDB x D_rest o) x o' = extendDB x D_rest o' := by
  funext x'
  by_cases h : x' = x
  · subst h; simp [extendDB]
  · simp [extendDB, h]

omit [Nonempty Y] in
/-- Decompose `sqNorm` over `(x, D_rest)` fibers. -/
private theorem sqNorm_eq_sum_fibers (φ : QState (COState (X × W) X Y)) :
    sqNorm φ = ∑ x : X, ∑ D_rest : {x' : X // x' ≠ x} → Option Y,
      sqNorm (fun p : W × Option Y => φ ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) := by
  rw [sqNorm, ← Equiv.sum_comp (coFiberEquiv X W Y).symm]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, coFiberEquiv, Equiv.coe_fn_symm_mk, sqNorm]
  rfl

/-- Concrete Zhandry compressed-oracle query unitary on `COState (X × W) X Y`.
On query register `x`, it applies `compressedOracleFiber (V x)` to `(w, D x)` while
leaving `x` and all other entries `D x'` (`x' ≠ x`) untouched. -/
noncomputable def compressedOracle (V : X → Y → QState W → QState W)
    (ψ : QState (COState (X × W) X Y)) : QState (COState (X × W) X Y) :=
  fun s =>
    compressedOracleFiber (V s.1.1)
      (fun p => ψ ⟨⟨s.1.1, p.1⟩, Function.update s.2 s.1.1 p.2⟩)
      ⟨s.1.2, s.2 s.1.1⟩

omit [Fintype X] [Fintype W] [Nonempty Y] in
/-- Under `coFiberEquiv`, `compressedOracle V` acts independently on each `(x, D_rest)` fiber. -/
theorem compressedOracle_on_fiber (V : X → Y → QState W → QState W)
    (ψ : QState (COState (X × W) X Y))
    (x : X) (D_rest : {x' : X // x' ≠ x} → Option Y) (p : W × Option Y) :
    compressedOracle V ψ ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩ =
      compressedOracleFiber (V x) (fun q => ψ ⟨⟨x, q.1⟩, extendDB x D_rest q.2⟩) p := by
  simp only [compressedOracle, extendDB_self, update_extendDB]

/-- `compressedOracle V` is unitary on `COState (X × W) X Y`. -/
theorem isUnitary_compressedOracle {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u)) :
    IsUnitary (compressedOracle V) where
  map_add ψ φ := by
    funext ⟨⟨x, w⟩, D⟩
    change compressedOracleFiber (V x)
        ((fun p : W × Option Y => ψ ⟨⟨x, p.1⟩, Function.update D x p.2⟩) +
         (fun p : W × Option Y => φ ⟨⟨x, p.1⟩, Function.update D x p.2⟩)) ⟨w, D x⟩ =
      compressedOracleFiber (V x)
        (fun p : W × Option Y => ψ ⟨⟨x, p.1⟩, Function.update D x p.2⟩) ⟨w, D x⟩ +
      compressedOracleFiber (V x)
        (fun p : W × Option Y => φ ⟨⟨x, p.1⟩, Function.update D x p.2⟩) ⟨w, D x⟩
    rw [(isUnitary_compressedOracleFiber (hV x)).map_add]
    rfl
  map_smul c ψ := by
    funext ⟨⟨x, w⟩, D⟩
    change compressedOracleFiber (V x)
        (c • fun p : W × Option Y => ψ ⟨⟨x, p.1⟩, Function.update D x p.2⟩) ⟨w, D x⟩ =
      c • compressedOracleFiber (V x)
        (fun p : W × Option Y => ψ ⟨⟨x, p.1⟩, Function.update D x p.2⟩) ⟨w, D x⟩
    rw [(isUnitary_compressedOracleFiber (hV x)).map_smul]
    rfl
  preserve_sqNorm ψ := by
    rw [sqNorm_eq_sum_fibers (compressedOracle V ψ), sqNorm_eq_sum_fibers ψ]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun D_rest _ => ?_
    have hfib :
        (fun p : W × Option Y => compressedOracle V ψ ⟨⟨x, p.1⟩, extendDB x D_rest p.2⟩) =
        compressedOracleFiber (V x) (fun q => ψ ⟨⟨x, q.1⟩, extendDB x D_rest q.2⟩) := by
      funext p; exact compressedOracle_on_fiber V ψ x D_rest p
    rw [hfib, (isUnitary_compressedOracleFiber (hV x)).preserve_sqNorm]

omit [Fintype W] [Fintype Y] [Nonempty Y] in
/-- Changing a single entry of a database increases `dbSize` by at most `1`. -/
theorem dbSize_le_update_add_one (D : X → Option Y) (x : X) (o : Option Y) :
    dbSize D ≤ dbSize (Function.update D x o) + 1 := by
  have hsub : (Finset.univ.filter fun x' : X => (D x').isSome) ⊆
      insert x (Finset.univ.filter fun x' : X => (Function.update D x o x').isSome) := by
    intro x' hx'
    rw [Finset.mem_filter] at hx'
    by_cases h : x' = x
    · subst h; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Function.update_of_ne h] using hx'.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

omit [Fintype W] [Fintype Y] [Nonempty Y] in
/-- Replacing `none` at `x` by any `o : Option Y` cannot decrease `dbSize`. -/
theorem dbSize_none_le_extend (x : X) (D_rest : {x' : X // x' ≠ x} → Option Y) (o : Option Y) :
    dbSize (extendDB x D_rest none) ≤ dbSize (extendDB x D_rest o) := by
  refine Finset.card_le_card fun x' hx' => ?_
  rw [Finset.mem_filter] at hx' ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  by_cases h : x' = x
  · subst h; simp [extendDB] at hx'
  · simpa [extendDB, h] using hx'.2

/-- Each query to `compressedOracle V` increases the supported database size by at most `1`. -/
theorem compressedOracle_dbSize_le {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u)) {k : ℕ} {ψ : QState (COState (X × W) X Y)}
    (hsupp : ∀ s, ψ s ≠ 0 → dbSize s.2 ≤ k) :
    ∀ s, compressedOracle V ψ s ≠ 0 → dbSize s.2 ≤ k + 1 := by
  rintro ⟨⟨x, w⟩, D⟩ hne
  have hex : ∃ p : W × Option Y, ψ ⟨⟨x, p.1⟩, Function.update D x p.2⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : (fun p : W × Option Y => ψ ⟨⟨x, p.1⟩, Function.update D x p.2⟩) = 0 := by
      funext p; exact hall p
    apply hne
    change compressedOracleFiber (V x)
      (fun p : W × Option Y => ψ ⟨⟨x, p.1⟩, Function.update D x p.2⟩) ⟨w, D x⟩ = 0
    rw [hzero, (isUnitary_compressedOracleFiber (hV x)).map_zero]
    rfl
  obtain ⟨⟨w', o⟩, hne'⟩ := hex
  exact (dbSize_le_update_add_one D x o).trans (Nat.add_le_add_right (hsupp _ hne') 1)

/-- Database size invariant along `runAlg` when every oracle query is `compressedOracle V`. -/
theorem runAlg_compressedOracle_dbSize {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V) :
    ∀ q : ℕ, ∀ s, runAlg alg q s ≠ 0 → dbSize s.2 ≤ q
  | 0, s, hs => by
    rw [alg.hInitEmpty s hs, dbSize_emptyDB]
  | q + 1, s, hs => by
    rw [runAlg, hO q] at hs
    exact compressedOracle_dbSize_le hV
      (liftAdv_preserves_db_support (Inv := fun D => dbSize D ≤ q) (alg.hAdvU q)
        (runAlg_compressedOracle_dbSize hV alg hO q)) s hs

/-- **Global Zhandry Transition-Norm Theorem on `COState (X × W) X Y`.**
For any monotone database predicate `Bad` whose fresh-entry hit fraction on databases
of size `≤ k` is at most `ε`, applying `compressedOracle V` to a state `ψ` supported
on `dbSize ≤ k` transitions norm at most `4 * √ε * normQ ψ` from `¬ Bad` into `Bad`. -/
theorem compressedOracle_transition_bound {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    {k : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hMono : ∀ D x u, Bad (Function.update D x none) → Bad (Function.update D x (some u)))
    (hFrac : ∀ D x, dbSize D ≤ k → D x = none → ¬ Bad D →
      Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => Bad (Function.update D x (some u))) ε)
    {ψ : QState (COState (X × W) X Y)}
    (hsupp : ∀ s, ψ s ≠ 0 → dbSize s.2 ≤ k) :
    normQ (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))) ≤
      4 * Real.sqrt ε * normQ ψ := by
  have hsq : sqNorm (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))) ≤
      16 * ε * sqNorm ψ := by
    rw [sqNorm_eq_sum_fibers, sqNorm_eq_sum_fibers ψ, Finset.mul_sum]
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
    -- Case 1: `dbSize D0 > k` => entire fiber vanishes.
    by_cases hsz : dbSize D0 ≤ k
    · -- Case 2: `Bad D0` => by monotonicity, `¬ Bad` vanishes on entire fiber.
      by_cases hBD0 : Bad D0
      · have hf0 : f = 0 := by
          funext ⟨w, o⟩
          have hBo : Bad (extendDB x D_rest o) := by
            cases o with
            | none => exact hBD0
            | some u =>
              have h1 : Bad (Function.update D0 x none) := by
                rwa [update_extendDB]
              simpa [D0, update_extendDB] using hMono D0 x u h1
          simp [f, proj, hBo]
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
        exact mul_nonneg (mul_nonneg (by norm_num) hε0) (sqNorm_nonneg _)
      · -- Case 3: `dbSize D0 ≤ k` and `¬ Bad D0` => apply `compressedOracleFiber_transition_bound`.
        let B : Y → Prop := fun u => Bad (Function.update D0 x (some u))
        have hB_frac : Cryptix.CertiFRI.Oracle.FractionLE B ε :=
          hFrac D0 x hsz (extendDB_self x D_rest none) hBD0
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
            16 * ε * sqNorm f := by
          rw [← normQ_sq]
          have hsq' := pow_le_pow_left₀ (normQ_nonneg _) htr 2
          calc (normQ _) ^ 2 ≤ (4 * Real.sqrt ε * normQ f) ^ 2 := hsq'
            _ = 16 * (Real.sqrt ε) ^ 2 * (normQ f) ^ 2 := by ring
            _ = 16 * ε * sqNorm f := by rw [Real.sq_sqrt hε0, normQ_sq]
        rw [hfib_eq]
        exact htr_sq.trans (mul_le_mul_of_nonneg_left hf_le (by positivity))
    · have hf0 : f = 0 := by
        funext ⟨w, o⟩
        have hψ0 : ψ ⟨⟨x, w⟩, extendDB x D_rest o⟩ = 0 := by
          by_contra hne
          have hle := hsupp _ hne
          exact hsz ((dbSize_none_le_extend x D_rest o).trans hle)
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
      exact mul_nonneg (mul_nonneg (by norm_num) hε0) (sqNorm_nonneg _)
  calc normQ (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ)))
      = Real.sqrt (sqNorm _) := rfl
    _ ≤ Real.sqrt (16 * ε * sqNorm ψ) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (16 * ε) * normQ ψ := Real.sqrt_mul (by positivity) _
    _ = 4 * Real.sqrt ε * normQ ψ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
          show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

end ConcreteCompressedOracle

/-! ## Part 4: Unconditional Compressed-Oracle BCS Lifting & Protocol `v7` 128-bit PQ -/

section BcsLifting

variable {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
  {X W Y D_dig : Type*}
  [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
  [Fintype D_dig] [Nonempty D_dig]

/-- A query-answer pair `(x, y)` flips the RBR state function `doomed` when `x` decodes
to a round-`i` challenge query (`i < r`) from a doomed transcript `t` and the extracted
challenge makes `t.snoc m c` not doomed. -/
def DbFlip (r : ℕ) (doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (x : X) (y : Y) : Prop :=
  match decodeChal x with
  | some ⟨i, t, m⟩ => i < r ∧ doomed i t ∧ ¬ doomed (i + 1) (t.snoc m (extractChal i y))
  | none => False

/-- A compressed database `D` contains an RBR state-flipping entry. -/
def DbHasFlip (r : ℕ) (doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (D : X → Option Y) : Prop :=
  ∃ x : X, ∃ y : Y, D x = some y ∧ DbFlip r doomed decodeChal extractChal x y

/-- A compressed database `D` supports the challenge chain of transcript `t`. -/
def DbSupports (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (D : X → Option Y) : {i : ℕ} → Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop
  | _, .nil => True
  | _, .snoc (i := i) t m c =>
      DbSupports decodeChal extractChal D t ∧
      ∃ x y, D x = some y ∧ decodeChal x = some ⟨i, t, m⟩ ∧ extractChal i y = c

omit [∀ i, Fintype (Chal i)] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
/-- In a compressed database with no RBR flip, every supported transcript of at most `r`
rounds remains doomed whenever the empty transcript is doomed. -/
theorem doomed_of_dbSupports {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg)}
    {extractChal : ∀ i, Y → Chal i}
    {D : X → Option Y}
    (hno : ¬ DbHasFlip r doomed decodeChal extractChal D)
    (hnil : doomed 0 .nil) :
    ∀ {i : ℕ} (t : Cryptix.CertiFRI.Oracle.Transcript Msg Chal i),
      i ≤ r → DbSupports decodeChal extractChal D t → doomed i t
  | _, .nil, _, _ => hnil
  | _, .snoc t m c, hi, hsup => by
    obtain ⟨hs, x, y, hDx, hdec, rfl⟩ := hsup
    have ht := doomed_of_dbSupports hno hnil t (Nat.le_of_succ_le hi) hs
    by_contra hnd
    exact hno ⟨x, y, hDx, by simp [DbFlip, hdec, Nat.lt_of_succ_le hi, ht, hnd]⟩

/-- A compressed database `D` contains a digest collision under observation `obs`. -/
def DbHasCollision (obs : X → Y → Option D_dig) (D : X → Option Y) : Prop :=
  ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ ∃ y₁ y₂ : Y, ∃ z : D_dig,
    D x₁ = some y₁ ∧ D x₂ = some y₂ ∧ obs x₁ y₁ = some z ∧ obs x₂ y₂ = some z

omit [∀ i, Fintype (Chal i)] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
theorem not_dbHasFlip_emptyDB (r : ℕ)
    (doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i) :
    ¬ DbHasFlip r doomed decodeChal extractChal (emptyDB (X := X) (Y := Y)) := by
  rintro ⟨x, y, h, _⟩
  simp [emptyDB] at h

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype D_dig] [Nonempty D_dig] in
theorem not_dbHasCollision_emptyDB (obs : X → Y → Option D_dig) :
    ¬ DbHasCollision obs (emptyDB (X := X) (Y := Y)) := by
  rintro ⟨x₁, _, _, y₁, _, _, h, _⟩
  simp [emptyDB] at h

omit [Fintype X] [DecidableEq X] [Nonempty Y] in
/-- Under `Cryptix.CertiFRI.Oracle.RbrSound` and fraction-preserving challenge extraction,
every query `x` has at most fraction `ε_rbr` of state-flipping answers. -/
theorem fractionLE_dbFlip {r : ℕ}
    {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (x : X) :
    Cryptix.CertiFRI.Oracle.FractionLE (DbFlip r doomed decodeChal extractChal x) ε_rbr := by
  unfold DbFlip
  cases hdec : decodeChal x with
  | none =>
    exact Cryptix.CertiFRI.Oracle.FractionLE.false.mono_right hε0
  | some p =>
    rcases p with ⟨i, t, m⟩
    by_cases h : i < r ∧ doomed i t
    · have hc := (hsound i h.1 t m h.2).mono_right (hε i h.1)
      exact (hExtract i _ _ hc).mono_left fun y hy => hy.2.2
    · exact (Cryptix.CertiFRI.Oracle.FractionLE.false.mono_right hε0).mono_left fun y hy =>
        h ⟨hy.1, hy.2.1⟩

omit [Nonempty Y] [Nonempty D_dig] in
/-- On a collision-free database `D` of size `≤ k` with `D x = none`, at most a
fraction `(k + 1) / |D_dig|` of answers to `x` create a collision. -/
theorem fractionLE_dbCollision_step {obs : X → Y → Option D_dig}
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    {D : X → Option Y} {x : X} {k : ℕ}
    (hsz : dbSize D ≤ k) (hno : ¬ DbHasCollision obs D) :
    Cryptix.CertiFRI.Oracle.FractionLE (fun u : Y => DbHasCollision obs (Function.update D x (some u)))
      (((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) := by
  let L : List X := (Finset.univ.filter fun x' : X => (D x').isSome).toList
  have hLlen : L.length = dbSize D := Finset.length_toList _
  have hentry : ∀ x' ∈ L,
      Cryptix.CertiFRI.Oracle.FractionLE
        (fun u : Y => ∃ y' z, D x' = some y' ∧ obs x' y' = some z ∧ obs x u = some z)
        (1 / (Fintype.card D_dig : ℝ)) := by
    intro x' _
    cases hD' : D x' with
    | none =>
      refine (Cryptix.CertiFRI.Oracle.FractionLE.false.mono_right (by positivity)).mono_left fun u hu => ?_
      rcases hu with ⟨_, _, h, _⟩
      simp at h
    | some y' =>
      cases hobs' : obs x' y' with
      | none =>
        refine (Cryptix.CertiFRI.Oracle.FractionLE.false.mono_right (by positivity)).mono_left fun u hu => ?_
        rcases hu with ⟨y'', z, hy, hz, _⟩
        cases hy
        simp [hobs'] at hz
      | some z =>
        refine (hObs x z).mono_left fun u hu => ?_
        rcases hu with ⟨y'', z', hy, hz', hzu⟩
        cases hy
        rw [hobs', Option.some.injEq] at hz'
        rw [hzu, hz']
  have hlist := Cryptix.CertiFRI.Oracle.FractionLE.exists_mem_list L hentry
  have hbound : (L.length : ℝ) * (1 / (Fintype.card D_dig : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ) := by
    rw [hLlen, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast (hsz.trans (Nat.le_succ k))
  refine (hlist.mono_right hbound).mono_left fun u hu => ?_
  rcases hu with ⟨x₁, x₂, hne, y₁, y₂, z, h1, h2, ho1, ho2⟩
  by_cases hx1 : x₁ = x
  · subst hx1
    have hx2ne : x₂ ≠ x₁ := hne.symm
    rw [Function.update_self, Option.some.injEq] at h1
    rw [Function.update_of_ne hx2ne] at h2
    subst h1
    refine ⟨x₂, ?_, y₂, z, h2, ho2, ho1⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [h2]⟩
  · by_cases hx2 : x₂ = x
    · subst hx2
      rw [Function.update_of_ne hx1] at h1
      rw [Function.update_self, Option.some.injEq] at h2
      subst h2
      refine ⟨x₁, ?_, y₁, z, h1, ho1, ho2⟩
      rw [Finset.mem_toList, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [h1]⟩
    · rw [Function.update_of_ne hx1] at h1
      rw [Function.update_of_ne hx2] at h2
      exact (hno ⟨x₁, x₂, hne, y₁, y₂, z, h1, h2, ho1, ho2⟩).elim

/-- Concrete Zhandry compressed-oracle RBR flip probability bound:
`measProb (DbHasFlip ...) (runAlg alg N) ≤ 16 * N ^ 2 * ε_rbr`. -/
theorem compressed_oracle_rbr_bound
    {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    [DecidablePred (DbHasFlip r doomed decodeChal extractChal)]
    (N : ℕ) :
    measProb (fun s => DbHasFlip r doomed decodeChal extractChal s.2) (runAlg alg N) ≤
      16 * (N : ℝ) ^ 2 * ε_rbr := by
  have hFlipMono : ∀ D x u,
      DbHasFlip r doomed decodeChal extractChal (Function.update D x none) →
      DbHasFlip r doomed decodeChal extractChal (Function.update D x (some u)) := by
    rintro D x u ⟨x', y', hDx', hfl⟩
    have hne : x' ≠ x := by
      rintro rfl
      simp at hDx'
    exact ⟨x', y', by simpa [Function.update_of_ne hne] using hDx', hfl⟩
  have h4 : 4 * Real.sqrt ε_rbr = Real.sqrt (16 * ε_rbr) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
      show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hFlipStep : ∀ k < N,
      normQ (proj (fun s => DbHasFlip r doomed decodeChal extractChal s.2)
        (alg.oracleU k (proj (fun s => ¬ DbHasFlip r doomed decodeChal extractChal s.2)
          (liftAdv (alg.advU k) (runAlg alg k))))) ≤
        Real.sqrt (16 * ε_rbr) * normQ (liftAdv (alg.advU k) (runAlg alg k)) := by
    intro k _
    rw [hO k]
    have htr := compressedOracle_transition_bound hV (DbHasFlip r doomed decodeChal extractChal)
      (k := k) hε0 hFlipMono
      (fun D x _ _ hno => by
        refine (fractionLE_dbFlip hsound hε hε0 decodeChal extractChal hExtract x).mono_left
          fun u hu => ?_
        rcases hu with ⟨x', y', hDx', hfl⟩
        by_cases hxx' : x' = x
        · subst hxx'
          rw [Function.update_self, Option.some.injEq] at hDx'
          rwa [hDx']
        · rw [Function.update_of_ne hxx'] at hDx'
          exact (hno ⟨x', y', hDx', hfl⟩).elim)
      (liftAdv_preserves_db_support (Inv := fun D => dbSize D ≤ k) (alg.hAdvU k)
        (runAlg_compressedOracle_dbSize hV alg hO k))
    rwa [h4] at htr
  exact qrom_rbr_hitting_bound alg (DbHasFlip r doomed decodeChal extractChal)
    (not_dbHasFlip_emptyDB r doomed decodeChal extractChal) (by norm_num) hε0 N hFlipStep

/-- Concrete Zhandry compressed-oracle collision probability bound:
`measProb (DbHasCollision obs) (runAlg alg N) ≤ 16 * N ^ 3 / |D_dig|`. -/
theorem compressed_oracle_collision_bound
    (obs : X → Y → Option D_dig)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    [DecidablePred (DbHasCollision obs)]
    (N : ℕ) :
    measProb (fun s => DbHasCollision obs s.2) (runAlg alg N) ≤
      16 * (N : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) := by
  have hCollMono : ∀ D x u,
      DbHasCollision obs (Function.update D x none) →
      DbHasCollision obs (Function.update D x (some u)) := by
    rintro D x u ⟨x₁, x₂, hne, y₁, y₂, z, h1, h2, ho1, ho2⟩
    have hx1 : x₁ ≠ x := by rintro rfl; simp at h1
    have hx2 : x₂ ≠ x := by rintro rfl; simp at h2
    exact ⟨x₁, x₂, hne, y₁, y₂, z,
      by simpa [Function.update_of_ne hx1] using h1,
      by simpa [Function.update_of_ne hx2] using h2, ho1, ho2⟩
  have hCollStep : ∀ k < N,
      normQ (proj (fun s => DbHasCollision obs s.2)
        (alg.oracleU k (proj (fun s => ¬ DbHasCollision obs s.2)
          (liftAdv (alg.advU k) (runAlg alg k))))) ≤
        Real.sqrt (16 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) *
          normQ (liftAdv (alg.advU k) (runAlg alg k)) := by
    intro k _
    rw [hO k]
    have htr := compressedOracle_transition_bound hV (DbHasCollision obs) (k := k)
      (by positivity) hCollMono
      (fun D x hsz _ hno => fractionLE_dbCollision_step hObs hsz hno)
      (liftAdv_preserves_db_support (Inv := fun D => dbSize D ≤ k) (alg.hAdvU k)
        (runAlg_compressedOracle_dbSize hV alg hO k))
    have h4 : 4 * Real.sqrt (((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) =
        Real.sqrt (16 * ((k + 1 : ℕ) : ℝ) / (Fintype.card D_dig : ℝ)) := by
      rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
        show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rwa [h4] at htr
  exact qrom_collision_bound alg (D := D_dig) (DbHasCollision obs)
    (not_dbHasCollision_emptyDB obs) (by norm_num) N hCollStep

/-- Concrete BCS lifting inequality proved unconditionally from Zhandry's compressed oracle. -/
theorem compressed_oracle_bcs_lift_bound
    {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option D_dig)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    (Q Nv : ℕ)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r doomed decodeChal extractChal s.2 ∨ DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤
      16 * (Q + Nv : ℝ) ^ 2 * ε_rbr +
      16 * (Q + Nv : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) := by
  let _ : DecidablePred (DbHasFlip r doomed decodeChal extractChal) := Classical.decPred _
  let _ : DecidablePred (DbHasCollision obs) := Classical.decPred _
  have hFlipProb := compressed_oracle_rbr_bound hsound hε hε0 decodeChal extractChal hExtract
    hV alg hO (Q + Nv)
  have hCollProb := compressed_oracle_collision_bound obs hObs hV alg hO (Q + Nv)
  have hNcast : ((Q + Nv : ℕ) : ℝ) = (Q + Nv : ℝ) := Nat.cast_add Q Nv
  rw [hNcast] at hFlipProb hCollProb
  exact (measProb_le_add_of_imp hForge _).trans (add_le_add hFlipProb hCollProb)

/-- **Unconditional Compressed-Oracle BCS Lifting Theorem (`compressed_oracle_bcs_lift`).**
For any `Q`-query quantum adversary + `Nv` verifier queries interacting with the concrete
Zhandry compressed oracle `compressedOracle V` against an `RbrSound` IOP (per-round error
`≤ ε_rbr`) and digest space `D_dig`, any forgery event `Forge` implying either an RBR flip
or a digest collision yields an **unconditional** `QromBcsLiftingModel D_dig` with
explicit constants `C1 = 16`, `C2 = 16` — zero custom axioms and zero `sorry`s. -/
noncomputable def compressed_oracle_bcs_lift
    {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option D_dig)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    (Q Nv : ℕ)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r doomed decodeChal extractChal s.2 ∨ DbHasCollision obs s.2) :
    QromBcsLiftingModel D_dig where
  C1 := 16
  C2 := 16
  hC1 := by norm_num
  hC2 := by norm_num
  Q := Q
  Nv := Nv
  ε_rbr := ε_rbr
  hε_nonneg := hε0
  forgeProb := measProb Forge (runAlg alg (Q + Nv))
  hforge_nonneg := measProb_nonneg Forge _
  hbound :=
    compressed_oracle_bcs_lift_bound hsound hε hε0 decodeChal extractChal hExtract
      obs hObs hV alg hO Q Nv Forge hForge

/-- **Unconditional Protocol `v7` 128-bit Post-Quantum Soundness (`v7_compressed_oracle_128bit_pq`).**
Directly instantiates `compressed_oracle_bcs_lift` over `Cryptix.CertiFRI.P3.Digest64`
(`|Digest64| = 2 ^ 512`) at `ε_rbr ≤ (3 / 4) / 2 ^ 261`, proving unconditionally
(zero custom axioms, zero `sorry`s) that for every `Q + Nv ≤ 2 ^ 128`,
`measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2`. -/
theorem v7_compressed_oracle_128bit_pq
    {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r doomed decodeChal extractChal s.2 ∨ DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  let m := compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract
    obs hObs hV alg hO Q Nv Forge hForge
  exact qrom_bcs_soundness_of_model m
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    hε_v7 hN

/-- Unconditional sub-unit corollary at `Q + Nv ≤ 2 ^ 128`: `measProb Forge < 1`. -/
theorem v7_compressed_oracle_128bit_pq_sub_one
    {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r doomed decodeChal extractChal s.2 ∨ DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  let m := compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract
    obs hObs hV alg hO Q Nv Forge hForge
  exact qrom_bcs_sub_one_of_model m
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    hε_v7 hN

/-- Unconditional quadratic advantage decay: for any `s ≤ 128` and `Q + Nv ≤ 2 ^ (128 - s)`,
`measProb Forge ≤ 1 / 2 ^ (2 * s)`. -/
theorem v7_compressed_oracle_128bit_pq_decay
    {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s', Forge s' →
      DbHasFlip r doomed decodeChal extractChal s'.2 ∨ DbHasCollision obs s'.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) := by
  let m := compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract
    obs hObs hV alg hO Q Nv Forge hForge
  exact qrom_bcs_advantage_decay_of_model m
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    hε_v7 hs hN

/-- **Unconditional Protocol `v6` 64-bit Post-Quantum Soundness (`v6_compressed_oracle_64bit_pq`).**
Directly instantiates `compressed_oracle_bcs_lift` over 32-byte `Cryptix.CertiFRI.P3.Digest`
(`|Digest| = 2 ^ 256`) at `ε_rbr ≤ (3 / 4) / 2 ^ 133`, proving unconditionally
(zero custom axioms, zero `sorry`s) that for every `Q + Nv ≤ 2 ^ 64`,
`measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 64) ^ 2`. -/
theorem v6_compressed_oracle_64bit_pq
    {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v6 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 64)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r doomed decodeChal extractChal s.2 ∨ DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  let m := compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract
    obs hObs hV alg hO Q Nv Forge hForge
  exact qrom_bcs_soundness_v6_of_model m
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    hε_v6 hN

/-- Unconditional sub-unit corollary for Protocol `v6` at `Q + Nv ≤ 2 ^ 64`: `measProb Forge < 1`. -/
theorem v6_compressed_oracle_64bit_pq_sub_one
    {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v6 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 64)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r doomed decodeChal extractChal s.2 ∨ DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  let m := compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract
    obs hObs hV alg hO Q Nv Forge hForge
  exact qrom_bcs_sub_one_v6_of_model m
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    hε_v6 hN

/-- Unconditional quadratic advantage decay for Protocol `v6`: for `s ≤ 64` and `Q + Nv ≤ 2 ^ (64 - s)`,
`measProb Forge ≤ 1 / 2 ^ (2 * s)`. -/
theorem v6_compressed_oracle_64bit_pq_decay
    {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v6 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hN : Q + Nv ≤ 2 ^ (64 - s))
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s', Forge s' →
      DbHasFlip r doomed decodeChal extractChal s'.2 ∨ DbHasCollision obs s'.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) := by
  let m := compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract
    obs hObs hV alg hO Q Nv Forge hForge
  exact qrom_bcs_advantage_decay_v6_of_model m
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    (by dsimp only [m, compressed_oracle_bcs_lift, cms19Conservative]; norm_num)
    hε_v6 hs hN

end BcsLifting

end Cryptix.CertiFRI.Qrom
