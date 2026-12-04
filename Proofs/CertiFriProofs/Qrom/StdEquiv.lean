import CertiFriProofs.Qrom.CompressedOracle

/-!
# Equivalence of Standard QROM and Zhandry's Compressed-Oracle QROM (Lemma 5)

This module proves the exact equivalence between the standard Quantum Random Oracle Model
(uniform superposition over all classical oracles `H : X → Y`) and Zhandry's compressed-oracle
model (`CertiFri.Qrom.compressedOracle`) formalized in `CertiFriProofs.Qrom.CompressedOracle`.

## Structure

1. **Standard QROM experiment (`StdState`, `stdOracle`, `stdInit`, `runWithOracle`, `stdRun`)**:
   * `StdState A X Y := A × (X → Y)` with adversary-lift `liftAdvStd` and standard oracle
     unitary `stdOracle V`.
   * `stdInit ψA`: uniform superposition `|ψA⟩ ⊗ |Φ_H⟩` over all random oracles `H : X → Y`.
   * `runWithOracle H advU V ψ0 q`: quantum query algorithm running against a fixed classical
     oracle `H`.
   * `stdRun advU V ψ0 q`: purified standard QROM execution.
   * `measProb_stdRun_eq_avg`: Born-rule probability on `stdRun` equals the exact uniform
     average over all `H : X → Y` of `measProb P (runWithOracle H advU V ψ0 q)`.
2. **Global decompression unitary (`decompAt`, `decompList`, `decompAll`)**:
   * Coordinate-wise decompression `decompAt x` applying `decomp1` to database entry `D x`,
     with commutativity `decompFiber_comm`, involution `decompAt_involution`, and unitarity
     `isUnitary_decompAt`.
   * Global decompression `decompAll` folding `decompAt` over all `x : X`, proved unitary
     (`isUnitary_decompAll`) and involutive (`decompAll_involution`).
   * Exact intertwining relations:
     - `decompAll_initState`: `decompAll (coInit ψ0) = embedStd (stdInit ψ0)`
     - `decompAll_liftAdv`: `decompAll (liftAdv U ψ) = liftAdv U (decompAll ψ)`
     - `decompAll_compressedOracle`: `decompAll (compressedOracle V ψ) = stdOracleOpt V (decompAll ψ)`
3. **Headline Equivalence Theorems (Zhandry Lemma 5)**:
   * `decompAll_runAlg_eq_embedStd`: `decompAll (runAlg coAlg q) = embedStd (stdRun advU V ψ0 q)`.
   * `stdQro_eq_compressedOracle_advProb` & `stdQro_eq_compressedOracle_advProb_co`:
     exact equality of adversary-register outcome probabilities in standard QROM and
     compressed-oracle QROM.
   * `stdQro_eq_compressedOracle_joint`: exact equality for joint adversary+oracle predicates
     after applying `decompAll`.
   * `stdQro_verifier_eq_compressedOracle`: running a `Q`-query adversary followed by an
     `Nv`-query verifier gives the exact same acceptance probability in standard QROM and
     compressed-oracle QROM.
-/

namespace CertiFri.Qrom

open scoped BigOperators

/-! ## Auxiliary linearity lemmas for `IsUnitary` -/

section UnitaryLinearity

variable {S : Type*} [Fintype S]

theorem IsUnitary.map_sub {U : QState S → QState S} (hU : IsUnitary U) (ψ φ : QState S) :
    U (ψ - φ) = U ψ - U φ := by
  rw [sub_eq_add_neg, hU.map_add, hU.map_neg, ← sub_eq_add_neg]

theorem IsUnitary.map_sum {ι : Type*} {U : QState S → QState S} (hU : IsUnitary U)
    (s : Finset ι) (f : ι → QState S) :
    U (∑ i ∈ s, f i) = ∑ i ∈ s, U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hU.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hU.map_add, ih, Finset.sum_insert ha]

end UnitaryLinearity

/-! ## Part 1: Standard QROM Experiment -/

/-- State space of the purified standard QROM experiment:
adversary register `A` paired with a full classical random oracle `H : X → Y`. -/
abbrev StdState (A X Y : Type*) := A × (X → Y)

/-- Lift an adversary unitary `UA` on `QState A` to `QState (StdState A X Y)` acting
trivially on the random-oracle register. -/
def liftAdvStd {A X Y : Type*} (UA : QState A → QState A)
    (ψ : QState (StdState A X Y)) : QState (StdState A X Y) :=
  fun s => UA (fun a' => ψ (a', s.2)) s.1

/-- Standard QROM oracle query unitary on `StdState (X × W) X Y`:
on `(x, w, H)`, applies `V x (H x)` on the `W` fiber while leaving `x` and `H` fixed. -/
def stdOracle {X W Y : Type*} (V : X → Y → QState W → QState W)
    (ψ : QState (StdState (X × W) X Y)) : QState (StdState (X × W) X Y) :=
  fun s => V s.1.1 (s.2 s.1.1) (fun w' => ψ ((s.1.1, w'), s.2)) s.1.2

/-- Initial state of the purified standard QROM experiment:
`|ψA⟩ ⊗ |Φ_H⟩`, uniform superposition over all classical oracles `H : X → Y`. -/
noncomputable def stdInit {A X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (ψA : QState A) : QState (StdState A X Y) :=
  fun s => ψA s.1 / ((Real.sqrt (Fintype.card (X → Y) : ℝ) : ℝ) : ℂ)

/-- Run a quantum query algorithm `(advU, ψ0)` for `q` queries against a fixed classical
oracle `H : X → Y`. -/
def runWithOracle {X W Y : Type*} (H : X → Y)
    (advU : ℕ → QState (X × W) → QState (X × W))
    (V : X → Y → QState W → QState W)
    (ψ0 : QState (X × W)) : ℕ → QState (X × W)
  | 0 => ψ0
  | q + 1 =>
      let ψ' := advU q (runWithOracle H advU V ψ0 q)
      fun p => V p.1 (H p.1) (fun w' => ψ' (p.1, w')) p.2

/-- Run a quantum query algorithm `(advU, ψ0)` for `q` queries in the purified standard QROM
experiment on `StdState (X × W) X Y`. -/
noncomputable def stdRun {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (advU : ℕ → QState (X × W) → QState (X × W))
    (V : X → Y → QState W → QState W)
    (ψ0 : QState (X × W)) : ℕ → QState (StdState (X × W) X Y)
  | 0 => stdInit ψ0
  | q + 1 => stdOracle V (liftAdvStd (advU q) (stdRun advU V ψ0 q))

section StandardQROM

variable {A X W Y : Type*} [Fintype A] [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y]
  [Nonempty Y]

omit [Nonempty Y] in
theorem isUnitary_liftAdvStd {UA : QState A → QState A} (hUA : IsUnitary UA) :
    IsUnitary (liftAdvStd (X := X) (Y := Y) UA) where
  map_add ψ φ := by
    funext ⟨a, H⟩
    change UA ((fun a' => ψ (a', H)) + (fun a' => φ (a', H))) a =
      UA (fun a' => ψ (a', H)) a + UA (fun a' => φ (a', H)) a
    rw [hUA.map_add]
    rfl
  map_smul c ψ := by
    funext ⟨a, H⟩
    change UA (c • fun a' => ψ (a', H)) a = c • UA (fun a' => ψ (a', H)) a
    rw [hUA.map_smul]
    rfl
  preserve_sqNorm ψ := by
    simp only [sqNorm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun H _ => ?_
    exact hUA.preserve_sqNorm (fun a => ψ (a, H))

omit [Nonempty Y] in
/-- `stdOracle V` is unitary whenever each fiber oracle `V x u` is unitary. -/
theorem isUnitary_stdOracle {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u)) :
    IsUnitary (stdOracle V) where
  map_add ψ φ := by
    funext ⟨⟨x, w⟩, H⟩
    change V x (H x) ((fun w' => ψ ((x, w'), H)) + (fun w' => φ ((x, w'), H))) w =
      V x (H x) (fun w' => ψ ((x, w'), H)) w + V x (H x) (fun w' => φ ((x, w'), H)) w
    rw [(hV x (H x)).map_add]
    rfl
  map_smul c ψ := by
    funext ⟨⟨x, w⟩, H⟩
    change V x (H x) (c • fun w' => ψ ((x, w'), H)) w =
      c • V x (H x) (fun w' => ψ ((x, w'), H)) w
    rw [(hV x (H x)).map_smul]
    rfl
  preserve_sqNorm ψ := by
    rw [sqNorm, Fintype.sum_prod_type_right, sqNorm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (hV x (H x)).preserve_sqNorm (fun w => ψ ((x, w), H))

/-- `stdInit ψA` is a unit state whenever `ψA` is a unit state. -/
theorem isUnitState_stdInit {ψA : QState A} (hψA : IsUnitState ψA) :
    IsUnitState (stdInit (X := X) (Y := Y) ψA) := by
  set M : ℝ := (Fintype.card (X → Y) : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hMne : M ≠ 0 := hMpos.ne'
  have hsqMpos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
  have hnorm : ∀ a : A,
      ‖ψA a / ((Real.sqrt M : ℝ) : ℂ)‖ ^ 2 = ‖ψA a‖ ^ 2 / M := by
    intro a
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqMpos, div_pow,
      Real.sq_sqrt hMpos.le]
  rw [IsUnitState, sqNorm, Fintype.sum_prod_type_right]
  change ∑ _H : X → Y, ∑ a : A, ‖ψA a / ((Real.sqrt M : ℝ) : ℂ)‖ ^ 2 = 1
  simp_rw [hnorm, ← Finset.sum_div]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (M * sqNorm ψA) / M = 1
  rw [hψA, mul_one, div_self hMne]

omit [Nonempty Y] in
/-- Pointwise factorization of `stdRun`: on each oracle branch `H`, the amplitude equals
`runWithOracle H advU V ψ0 q` scaled by `1 / √|X → Y|`. -/
theorem stdRun_apply
    {advU : ℕ → QState (X × W) → QState (X × W)} (hAdvU : ∀ k, IsUnitary (advU k))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (ψ0 : QState (X × W)) :
    ∀ (q : ℕ) (p : X × W) (H : X → Y),
      stdRun advU V ψ0 q (p, H) =
        runWithOracle H advU V ψ0 q p / ((Real.sqrt (Fintype.card (X → Y) : ℝ) : ℝ) : ℂ)
  | 0, _, _ => rfl
  | q + 1, (x, w), H => by
      set c : ℂ := (((Real.sqrt (Fintype.card (X → Y) : ℝ) : ℝ) : ℂ))⁻¹
      have hdiv : ∀ z : ℂ, z / ((Real.sqrt (Fintype.card (X → Y) : ℝ) : ℝ) : ℂ) = c * z := fun z => by
        rw [div_eq_inv_mul]
      have hih : (fun a' => stdRun advU V ψ0 q (a', H)) = c • runWithOracle H advU V ψ0 q := by
        funext a'
        rw [stdRun_apply hAdvU hV ψ0 q a' H, hdiv]
        rfl
      have hadv : (fun w' => liftAdvStd (advU q) (stdRun advU V ψ0 q) ((x, w'), H)) =
          c • fun w' => advU q (runWithOracle H advU V ψ0 q) (x, w') := by
        funext w'
        change advU q (fun a' => stdRun advU V ψ0 q (a', H)) (x, w') =
          c * advU q (runWithOracle H advU V ψ0 q) (x, w')
        rw [hih, (hAdvU q).map_smul]
        rfl
      change V x (H x) (fun w' => liftAdvStd (advU q) (stdRun advU V ψ0 q) ((x, w'), H)) w =
        V x (H x) (fun w' => advU q (runWithOracle H advU V ψ0 q) (x, w')) w /
          ((Real.sqrt (Fintype.card (X → Y) : ℝ) : ℝ) : ℂ)
      rw [hadv, (hV x (H x)).map_smul, hdiv]
      rfl

/-- Joint Born-rule probability on `stdRun` equals the exact uniform average over all
classical oracles `H : X → Y`. -/
theorem measProb_stdRun_eq_avg_joint
    {advU : ℕ → QState (X × W) → QState (X × W)} (hAdvU : ∀ k, IsUnitary (advU k))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (ψ0 : QState (X × W)) (q : ℕ)
    (P : StdState (X × W) X Y → Prop) [DecidablePred P] :
    measProb P (stdRun advU V ψ0 q) =
      (1 / (Fintype.card (X → Y) : ℝ)) *
        ∑ H : X → Y, measProb (fun a => P (a, H)) (runWithOracle H advU V ψ0 q) := by
  set M : ℝ := (Fintype.card (X → Y) : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hsqMpos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
  rw [measProb, sqNorm, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [measProb, sqNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hP : P (a, H)
  · simp only [proj, hP, ↓reduceIte, stdRun_apply hAdvU hV ψ0 q a H]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqMpos, div_pow,
      Real.sq_sqrt hMpos.le, one_div_mul_eq_div]
  · simp [proj, hP]

/-- **Exact Born-rule average over uniform random oracle `H` (`measProb_stdRun_eq_avg`).**
For any adversary-register predicate `P : X × W → Prop`, measuring `P` on `stdRun` gives
the exact uniform average over all classical oracles `H : X → Y` of `measProb P (runWithOracle H ...)`. -/
theorem measProb_stdRun_eq_avg
    {advU : ℕ → QState (X × W) → QState (X × W)} (hAdvU : ∀ k, IsUnitary (advU k))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (ψ0 : QState (X × W)) (q : ℕ)
    (P : X × W → Prop) [DecidablePred P] :
    measProb (fun s => P s.1) (stdRun advU V ψ0 q) =
      (1 / (Fintype.card (X → Y) : ℝ)) *
        ∑ H : X → Y, measProb P (runWithOracle H advU V ψ0 q) :=
  measProb_stdRun_eq_avg_joint hAdvU hV ψ0 q (fun s => P s.1)

end StandardQROM

/-! ## Part 2: Global Decompression Unitary `decompAll` on `COState A X Y` -/

section GlobalDecompression

variable {A X W Y : Type*} [Fintype A] [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y]
  [Nonempty Y]

/-- Single-entry decompression `decomp1` is an exact involution: `decomp1 (decomp1 f) = f`. -/
theorem decomp1_involution (f : QState (Option Y)) : decomp1 (decomp1 f) = f := by
  set N : ℝ := (Fintype.card Y : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNne : N ≠ 0 := hNpos.ne'
  have hsqNpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsqNne : Real.sqrt N ≠ 0 := hsqNpos.ne'
  have hNcast : ((Fintype.card Y : ℕ) : ℂ) = (N : ℂ) := by simp [N]
  have hN_inv : (N : ℂ) * (((1 / N) : ℝ) : ℂ) = 1 := by
    norm_cast
    field_simp
  have hsq_sq : (((1 / Real.sqrt N) : ℝ) : ℂ) * (((1 / Real.sqrt N) : ℝ) : ℂ) =
      (((1 / N) : ℝ) : ℂ) := by
    norm_cast
    rw [one_div_mul_one_div, Real.mul_self_sqrt hNpos.le]
  have hN_sq : (N : ℂ) * (((1 / Real.sqrt N) : ℝ) : ℂ) = ((Real.sqrt N : ℝ) : ℂ) := by
    norm_cast
    rw [mul_one_div, div_eq_iff hsqNne, Real.mul_self_sqrt hNpos.le]
  have hsq_inv : (((1 / Real.sqrt N) : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = 1 := by
    norm_cast
    field_simp
  have hinv_sq : (((1 / N) : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) =
      (((1 / Real.sqrt N) : ℝ) : ℂ) := by
    norm_cast
    rw [one_div_mul_eq_div, div_eq_iff hNne, one_div_mul_eq_div, eq_div_iff hsqNne,
      Real.mul_self_sqrt hNpos.le]
  have hsum_decomp : ∑ u : Y, decomp1 f (some u) = ((Real.sqrt N : ℝ) : ℂ) * f none := by
    simp only [decomp1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hNcast]
    calc (∑ u : Y, f (some u)) - (N : ℂ) * ((((1 / N) : ℝ) : ℂ) * ∑ v : Y, f (some v)) +
            (N : ℂ) * ((((1 / Real.sqrt N) : ℝ) : ℂ) * f none)
        = (∑ u : Y, f (some u)) - ((N : ℂ) * (((1 / N) : ℝ) : ℂ)) * (∑ v : Y, f (some v)) +
            ((N : ℂ) * (((1 / Real.sqrt N) : ℝ) : ℂ)) * f none := by ring
      _ = ((Real.sqrt N : ℝ) : ℂ) * f none := by rw [hN_inv, hN_sq]; ring
  funext o
  cases o with
  | none =>
    change (((1 / Real.sqrt N) : ℝ) : ℂ) * ∑ u : Y, decomp1 f (some u) = f none
    rw [hsum_decomp]
    calc (((1 / Real.sqrt N) : ℝ) : ℂ) * (((Real.sqrt N : ℝ) : ℂ) * f none)
        = ((((1 / Real.sqrt N) : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ)) * f none := by ring
      _ = f none := by rw [hsq_inv, one_mul]
  | some u =>
    change decomp1 f (some u) - (((1 / N) : ℝ) : ℂ) * (∑ v : Y, decomp1 f (some v)) +
        (((1 / Real.sqrt N) : ℝ) : ℂ) * decomp1 f none = f (some u)
    rw [hsum_decomp]
    change f (some u) - (((1 / N) : ℝ) : ℂ) * (∑ v : Y, f (some v)) +
            (((1 / Real.sqrt N) : ℝ) : ℂ) * f none -
          (((1 / N) : ℝ) : ℂ) * (((Real.sqrt N : ℝ) : ℂ) * f none) +
          (((1 / Real.sqrt N) : ℝ) : ℂ) * ((((1 / Real.sqrt N) : ℝ) : ℂ) * ∑ v : Y, f (some v)) =
      f (some u)
    calc f (some u) - (((1 / N) : ℝ) : ℂ) * (∑ v : Y, f (some v)) +
            (((1 / Real.sqrt N) : ℝ) : ℂ) * f none -
          (((1 / N) : ℝ) : ℂ) * (((Real.sqrt N : ℝ) : ℂ) * f none) +
          (((1 / Real.sqrt N) : ℝ) : ℂ) * ((((1 / Real.sqrt N) : ℝ) : ℂ) * ∑ v : Y, f (some v))
        = f (some u) - (((1 / N) : ℝ) : ℂ) * (∑ v : Y, f (some v)) +
            (((1 / Real.sqrt N) : ℝ) : ℂ) * f none -
          ((((1 / N) : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ)) * f none +
          ((((1 / Real.sqrt N) : ℝ) : ℂ) * (((1 / Real.sqrt N) : ℝ) : ℂ)) *
            (∑ v : Y, f (some v)) := by ring
      _ = f (some u) := by rw [hinv_sq, hsq_sq]; ring

omit [Nonempty Y] in
/-- `decomp1` commutes with any unitary operator `U` acting on an independent register `W`. -/
theorem decomp1_unitary_comm {U : QState W → QState W} (hU : IsUnitary U)
    (g : W → Option Y → ℂ) (o : Option Y) (w : W) :
    decomp1 (fun o' => U (fun w' => g w' o') w) o = U (fun w' => decomp1 (g w') o) w := by
  cases o with
  | none =>
    change (((1 / Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) *
        ∑ u : Y, U (fun w' => g w' (some u)) w =
      U (fun w' => (((1 / Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) * ∑ u : Y, g w' (some u)) w
    have hfun : (fun w' => (((1 / Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) *
          ∑ u : Y, g w' (some u)) =
        (((1 / Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) •
          ∑ u : Y, (fun w' => g w' (some u)) := by
      funext w'
      simp [Finset.sum_apply]
    rw [hfun, hU.map_smul, hU.map_sum]
    simp [Finset.sum_apply]
  | some u =>
    have hfun : (fun w' => decomp1 (g w') (some u)) =
        (fun w' => g w' (some u)) -
          (((1 / (Fintype.card Y : ℝ)) : ℝ) : ℂ) • (∑ v : Y, fun w' => g w' (some v)) +
          (((1 / Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) • (fun w' => g w' none) := by
      funext w'
      simp [decomp1, Finset.sum_apply]
    rw [hfun, hU.map_add, hU.map_sub, hU.map_smul, hU.map_smul, hU.map_sum]
    simp [decomp1, Finset.sum_apply]

/-- `decomp1` commutes with itself across two independent `Option Y` coordinates. -/
theorem decomp1_comm (g : Option Y → Option Y → ℂ) (o₁ o₂ : Option Y) :
    decomp1 (fun o => decomp1 (fun o' => g o o') o₂) o₁ =
      decomp1 (fun o' => decomp1 (fun o => g o o') o₁) o₂ :=
  decomp1_unitary_comm (W := Option Y) (Y := Y) isUnitary_decomp1
    (fun o' o => g o o') o₁ o₂

/-- Coordinate-wise decompression unitary on `COState A X Y`: applies `decomp1` to the
`x`-th database entry `D x` while leaving `a` and all other entries `D x'` (`x' ≠ x`) fixed. -/
noncomputable def decompAt (x : X) (ψ : QState (COState A X Y)) : QState (COState A X Y) :=
  fun s => decomp1 (fun o => ψ (s.1, Function.update s.2 x o)) (s.2 x)

omit [Fintype A] [Fintype X] [Fintype W] in
theorem decompAt_involution (x : X) (ψ : QState (COState A X Y)) :
    decompAt x (decompAt x ψ) = ψ := by
  funext ⟨a, D⟩
  have hinner : (fun o => decompAt x ψ (a, Function.update D x o)) =
      decomp1 (fun o' => ψ (a, Function.update D x o')) := by
    funext o
    simp only [decompAt, Function.update_idem, Function.update_self]
  change decomp1 (fun o => decompAt x ψ (a, Function.update D x o)) (D x) = ψ (a, D)
  rw [hinner, decomp1_involution]
  simp

/-- Fiber equivalence splitting `COState A X Y` at a single database coordinate `x`. -/
def coAtEquiv (A X Y : Type*) [DecidableEq X] (x : X) :
    COState A X Y ≃ (A × ({x' : X // x' ≠ x} → Option Y)) × Option Y where
  toFun s := ⟨⟨s.1, fun x' => s.2 x'.1⟩, s.2 x⟩
  invFun p := ⟨p.1.1, extendDB x p.1.2 p.2⟩
  left_inv := by
    rintro ⟨a, D⟩
    ext
    · rfl
    · simp only [extendDB]
      split_ifs with h
      · subst h; rfl
      · rfl
  right_inv := by
    rintro ⟨⟨a, D_rest⟩, o⟩
    refine Prod.ext (Prod.ext rfl ?_) (extendDB_self x D_rest o)
    funext ⟨x', hx'⟩
    simp [extendDB, hx']

omit [Fintype W] in
theorem isUnitary_decompAt (x : X) : IsUnitary (decompAt (A := A) (X := X) (Y := Y) x) where
  map_add ψ φ := by
    funext ⟨a, D⟩
    change decomp1 ((fun o => ψ (a, Function.update D x o)) +
        (fun o => φ (a, Function.update D x o))) (D x) =
      decomp1 (fun o => ψ (a, Function.update D x o)) (D x) +
        decomp1 (fun o => φ (a, Function.update D x o)) (D x)
    rw [isUnitary_decomp1.map_add]
    rfl
  map_smul c ψ := by
    funext ⟨a, D⟩
    change decomp1 (c • fun o => ψ (a, Function.update D x o)) (D x) =
      c • decomp1 (fun o => ψ (a, Function.update D x o)) (D x)
    rw [isUnitary_decomp1.map_smul]
    rfl
  preserve_sqNorm ψ := by
    rw [sqNorm, ← Equiv.sum_comp (coAtEquiv A X Y x).symm,
      sqNorm, ← Equiv.sum_comp (coAtEquiv A X Y x).symm]
    simp only [Fintype.sum_prod_type, coAtEquiv, Equiv.coe_fn_symm_mk]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun D_rest _ => ?_
    have hfib : ∀ o : Option Y,
        decompAt x ψ (a, extendDB x D_rest o) =
          decomp1 (fun o' => ψ (a, extendDB x D_rest o')) o := fun o => by
      simp only [decompAt, extendDB_self, update_extendDB]
    simp_rw [hfib]
    exact isUnitary_decomp1.preserve_sqNorm (fun o => ψ (a, extendDB x D_rest o))

omit [Fintype A] [Fintype X] [Fintype W] in
/-- Coordinate-wise decompression operators at distinct coordinates `x ≠ x'` commute. -/
theorem decompFiber_comm {x x' : X} (hne : x ≠ x') :
    decompAt (A := A) (X := X) (Y := Y) x ∘ decompAt x' = decompAt x' ∘ decompAt x := by
  funext ψ ⟨a, D⟩
  simp only [Function.comp_apply, decompAt, Function.update_of_ne hne,
    Function.update_of_ne hne.symm]
  have hupd : ∀ o o',
      Function.update (Function.update D x o) x' o' =
        Function.update (Function.update D x' o') x o := fun o o' =>
    Function.update_comm hne o o' D
  simp_rw [hupd]
  exact decomp1_comm (fun o o' => ψ (a, Function.update (Function.update D x' o') x o))
    (D x) (D x')

omit [Fintype A] [Fintype X] [Fintype W] in
/-- Coordinate-wise decompression operators commute for all `x, x' : X` (including `x = x'`). -/
theorem decompAt_comm_all (x x' : X) :
    decompAt (A := A) (X := X) (Y := Y) x ∘ decompAt x' = decompAt x' ∘ decompAt x := by
  by_cases h : x = x'
  · subst h; rfl
  · exact decompFiber_comm h

omit [Fintype X] [Fintype W] [Nonempty Y] in
/-- Coordinate-wise decompression commutes with every adversary unitary `liftAdv U`. -/
theorem decompAt_liftAdv {U : QState A → QState A} (hU : IsUnitary U) (x : X)
    (ψ : QState (COState A X Y)) :
    decompAt x (liftAdv U ψ) = liftAdv U (decompAt x ψ) := by
  funext ⟨a, D⟩
  exact decomp1_unitary_comm hU (fun a' o => ψ (a', Function.update D x o)) (D x) a

/-- Apply `decompAt` sequentially over a list of coordinates `l : List X`. -/
noncomputable def decompList : List X → QState (COState A X Y) → QState (COState A X Y)
  | [], ψ => ψ
  | x :: xs, ψ => decompAt x (decompList xs ψ)

omit [Fintype W] in
theorem isUnitary_decompList : ∀ l : List X, IsUnitary (decompList (A := A) (X := X) (Y := Y) l)
  | [] => IsUnitary.id
  | x :: xs => (isUnitary_decompAt x).comp (isUnitary_decompList xs)

omit [Fintype A] [Fintype X] [Fintype W] in
theorem decompAt_decompList_comm (x : X) :
    ∀ (l : List X) (ψ : QState (COState A X Y)),
      decompAt x (decompList l ψ) = decompList l (decompAt x ψ)
  | [], _ => rfl
  | y :: ys, ψ => by
    simp only [decompList]
    rw [← decompAt_decompList_comm x ys ψ]
    exact congrFun (decompAt_comm_all x y) (decompList ys ψ)

omit [Fintype A] [Fintype X] [Fintype W] in
theorem decompList_perm {l₁ l₂ : List X} (hperm : l₁.Perm l₂) :
    decompList (A := A) (X := X) (Y := Y) l₁ = decompList l₂ := by
  induction hperm with
  | nil => rfl
  | cons x _ ih =>
    funext ψ
    simp only [decompList, ih]
  | swap x y l =>
    funext ψ
    simp only [decompList]
    exact congrFun (decompAt_comm_all y x) (decompList l ψ)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Fintype A] [Fintype X] [Fintype W] in
theorem decompList_involution :
    ∀ (l : List X) (_hnd : l.Nodup) (ψ : QState (COState A X Y)),
      decompList l (decompList l ψ) = ψ
  | [], _, _ => rfl
  | x :: xs, hnd, ψ => by
    rw [List.nodup_cons] at hnd
    simp only [decompList]
    rw [← decompAt_decompList_comm x xs (decompList xs ψ), decompAt_involution,
      decompList_involution xs hnd.2 ψ]

omit [Fintype X] [Fintype W] [Nonempty Y] in
theorem decompList_liftAdv {U : QState A → QState A} (hU : IsUnitary U) :
    ∀ (l : List X) (ψ : QState (COState A X Y)),
      decompList l (liftAdv U ψ) = liftAdv U (decompList l ψ)
  | [], _ => rfl
  | x :: xs, ψ => by
    simp only [decompList, decompList_liftAdv hU xs ψ, decompAt_liftAdv hU x]

/-- Global decompression unitary `decompAll` on `COState A X Y`, applying `decomp1` to every
database coordinate `x : X`. -/
noncomputable def decompAll (ψ : QState (COState A X Y)) : QState (COState A X Y) :=
  decompList (Finset.univ : Finset X).toList ψ

omit [Fintype W] in
/-- `decompAll` is unitary on `COState A X Y`. -/
theorem isUnitary_decompAll : IsUnitary (decompAll (A := A) (X := X) (Y := Y)) :=
  isUnitary_decompList _

omit [Fintype A] [Fintype W] in
/-- `decompAll` is an exact involution: `decompAll (decompAll ψ) = ψ`. -/
theorem decompAll_involution (ψ : QState (COState A X Y)) :
    decompAll (decompAll ψ) = ψ :=
  decompList_involution _ (Finset.nodup_toList _) ψ

omit [Fintype W] [Nonempty Y] in
/-- `decompAll` commutes with every adversary unitary `liftAdv U`. -/
theorem decompAll_liftAdv {U : QState A → QState A} (hU : IsUnitary U)
    (ψ : QState (COState A X Y)) :
    decompAll (liftAdv U ψ) = liftAdv U (decompAll ψ) :=
  decompList_liftAdv hU _ ψ

omit [Fintype A] [Fintype W] in
/-- Factor `decompAll` by pulling an arbitrary coordinate `x : X` to the front. -/
theorem decompAll_eq_decompAt_erase (x : X) (ψ : QState (COState A X Y)) :
    decompAll ψ = decompAt x (decompList (Finset.univ.erase x).toList ψ) := by
  have hperm : (Finset.univ : Finset X).toList.Perm (x :: (Finset.univ.erase x).toList) := by
    have hnd1 : (Finset.univ : Finset X).toList.Nodup := Finset.nodup_toList _
    have hxnot : x ∉ (Finset.univ.erase x).toList := by
      simp
    have hnd2 : (x :: (Finset.univ.erase x).toList).Nodup :=
      List.nodup_cons.mpr ⟨hxnot, Finset.nodup_toList _⟩
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro y
    simp only [Finset.mem_toList, Finset.mem_univ, List.mem_cons, Finset.mem_erase, and_true,
      true_iff]
    exact eq_or_ne y x
  change decompList (Finset.univ : Finset X).toList ψ =
    decompList (x :: (Finset.univ.erase x).toList) ψ
  rw [decompList_perm hperm]

omit [Fintype A] [Fintype X] [Fintype W] in
/-- `decompAt x` commutes with `proj` on any adversary-register predicate `P : A → Prop`. -/
theorem decompAt_proj_adv (P : A → Prop) [DecidablePred P] (x : X)
    (ψ : QState (COState A X Y)) :
    decompAt x (proj (fun s => P s.1) ψ) = proj (fun s => P s.1) (decompAt x ψ) := by
  funext ⟨a, D⟩
  by_cases hP : P a
  · simp [decompAt, proj, hP]
  · simp only [proj, hP, ↓reduceIte]
    have hzero : (fun o => proj (fun s : COState A X Y => P s.1) ψ (a, Function.update D x o)) = 0 := by
      funext o
      simp [proj, hP]
    change decomp1 (fun o => proj (fun s : COState A X Y => P s.1) ψ (a, Function.update D x o)) (D x) = 0
    rw [hzero, isUnitary_decomp1.map_zero]
    rfl

omit [Fintype A] [Fintype X] [Fintype W] in
/-- `decompList` commutes with `proj` on any adversary-register predicate `P : A → Prop`. -/
theorem decompList_proj_adv (P : A → Prop) [DecidablePred P] :
    ∀ (l : List X) (ψ : QState (COState A X Y)),
      decompList l (proj (fun s => P s.1) ψ) = proj (fun s => P s.1) (decompList l ψ)
  | [], _ => rfl
  | x :: xs, ψ => by
    simp only [decompList, decompList_proj_adv P xs ψ, decompAt_proj_adv P x]

omit [Fintype A] [Fintype W] in
/-- `decompAll` commutes with `proj` on any adversary-register predicate `P : A → Prop`. -/
theorem decompAll_proj_adv (P : A → Prop) [DecidablePred P] (ψ : QState (COState A X Y)) :
    decompAll (proj (fun s => P s.1) ψ) = proj (fun s => P s.1) (decompAll ψ) :=
  decompList_proj_adv P _ ψ

omit [Fintype W] in
/-- Applying `decompAll` leaves the Born-rule probability of any adversary-register predicate
completely unchanged. -/
theorem measProb_adv_decompAll (P : A → Prop) [DecidablePred P] (ψ : QState (COState A X Y)) :
    measProb (fun s => P s.1) (decompAll ψ) = measProb (fun s => P s.1) ψ := by
  rw [measProb, ← decompAll_proj_adv, isUnitary_decompAll.preserve_sqNorm, measProb]

/-! ### Initial state & embedding of `StdState` into `COState` -/

/-- Compressed-oracle initial state `|ψA⟩ ⊗ |emptyDB⟩`. -/
def coInit {A X Y : Type*} [Fintype X] (ψA : QState A) : QState (COState A X Y) :=
  fun s => if ∀ x : X, (s.2 x).isNone then ψA s.1 else 0

/-- Embed a standard-QROM state `QState (StdState A X Y)` into `QState (COState A X Y)`,
supported on total databases `fun x => some (H x)`. -/
def embedStd {A X Y : Type*} [Fintype X] (ψ : QState (StdState A X Y)) :
    QState (COState A X Y) :=
  fun s =>
    if h : ∀ x : X, (s.2 x).isSome then
      ψ (s.1, fun x => (s.2 x).get (h x))
    else 0

omit [Fintype A] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] in
theorem coInit_support_emptyDB (ψA : QState A) :
    ∀ s, coInit (X := X) (Y := Y) ψA s ≠ 0 → s.2 = emptyDB := by
  rintro ⟨a, D⟩ hne
  by_cases h : ∀ x : X, (D x).isNone
  · funext x
    exact Option.isNone_iff_eq_none.mp (h x)
  · exfalso
    apply hne
    simp only [coInit, h, ↓reduceIte]

omit [Fintype A] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] in
theorem eq_coInit_of_support_emptyDB {ψ : QState (COState A X Y)}
    (hEmpty : ∀ s, ψ s ≠ 0 → s.2 = emptyDB) :
    ψ = coInit (fun a => ψ (a, emptyDB)) := by
  funext ⟨a, D⟩
  by_cases h : ∀ x : X, (D x).isNone
  · have hD : D = emptyDB := by
      funext x
      exact Option.isNone_iff_eq_none.mp (h x)
    subst hD
    simp [coInit, emptyDB]
  · simp only [coInit, h, ↓reduceIte]
    by_contra hne
    have hD : D = emptyDB := hEmpty (a, D) hne
    subst hD
    apply h
    intro x
    rfl

omit [Fintype W] [Nonempty Y] in
theorem isUnitState_coInit {ψA : QState A} (hψA : IsUnitState ψA) :
    IsUnitState (coInit (X := X) (Y := Y) ψA) := by
  classical
  rw [IsUnitState, sqNorm, Fintype.sum_prod_type_right]
  have hsingle : ∀ D : X → Option Y,
      (∑ a : A, ‖coInit ψA (a, D)‖ ^ 2) = if D = emptyDB then sqNorm ψA else 0 := by
    intro D
    by_cases hD : D = emptyDB
    · subst hD
      simp [coInit, emptyDB, sqNorm]
    · have hnot : ¬ ∀ x : X, (D x).isNone := by
        intro hall
        apply hD
        funext x
        exact Option.isNone_iff_eq_none.mp (hall x)
      simp only [coInit, hnot, ↓reduceIte, norm_zero, zero_pow two_ne_zero,
        Finset.sum_const_zero, hD]
  simp_rw [hsingle]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hψA

omit [Fintype A] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] in
theorem embedStd_total (ψ : QState (StdState A X Y)) (a : A) (H : X → Y) :
    embedStd ψ (a, fun x => some (H x)) = ψ (a, H) := by
  have htot : ∀ x : X, (some (H x)).isSome := fun _ => rfl
  simp [embedStd, htot]

private theorem sqrt_pow_eq (x : ℝ) (hx : 0 ≤ x) :
    ∀ n : ℕ, (Real.sqrt x) ^ n = Real.sqrt (x ^ n)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ, sqrt_pow_eq x hx n, Real.sqrt_mul (pow_nonneg hx n)]

omit [Fintype A] [Fintype W] in
private theorem decompList_coInit (ψA : QState A) :
    ∀ (l : List X) (_hnd : l.Nodup) (a : A) (D : X → Option Y),
      decompList l (coInit (X := X) (Y := Y) ψA) (a, D) =
        if (∀ x ∈ l, (D x).isSome) ∧ (∀ x ∉ l, (D x).isNone) then
          ψA a / (((Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) ^ l.length
        else 0
  | [], _, a, D => by
      simp [decompList, coInit]
  | x :: xs, hnd, a, D => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hxnot, hndxs⟩
      set φ : QState (COState A X Y) := decompList xs (coInit (X := X) (Y := Y) ψA)
      set r : ℂ := ((Real.sqrt (Fintype.card Y : ℝ) : ℝ) : ℂ)
      have hφ : ∀ o : Option Y,
          φ (a, Function.update D x o) =
            if (∀ x' ∈ xs, (D x').isSome) ∧ (∀ x' ∉ x :: xs, (D x').isNone) ∧ o.isNone then
              ψA a / r ^ xs.length
            else 0 := by
        intro o
        change decompList xs (coInit (X := X) (Y := Y) ψA) (a, Function.update D x o) = _
        rw [decompList_coInit ψA xs hndxs a (Function.update D x o)]
        have hcond :
            ((∀ x' ∈ xs, (Function.update D x o x').isSome) ∧
              (∀ x' ∉ xs, (Function.update D x o x').isNone)) ↔
            ((∀ x' ∈ xs, (D x').isSome) ∧ (∀ x' ∉ x :: xs, (D x').isNone) ∧ o.isNone) := by
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun x' hx' => ?_, fun x' hx' => ?_, ?_⟩
            · have hne : x' ≠ x := fun h => hxnot (h ▸ hx')
              simpa [Function.update_of_ne hne] using h1 x' hx'
            · simp only [List.mem_cons, not_or] at hx'
              simpa [Function.update_of_ne hx'.1] using h2 x' hx'.2
            · simpa [Function.update_self] using h2 x hxnot
          · rintro ⟨h1, h2, ho⟩
            refine ⟨fun x' hx' => ?_, fun x' hx' => ?_⟩
            · have hne : x' ≠ x := fun h => hxnot (h ▸ hx')
              simpa [Function.update_of_ne hne] using h1 x' hx'
            · by_cases hxx' : x' = x
              · subst hxx'; simpa [Function.update_self] using ho
              · have hxnot2 : x' ∉ x :: xs := by simp [hxx', hx']
                simpa [Function.update_of_ne hxx'] using h2 x' hxnot2
        simp only [hcond]
        rfl
      change decomp1 (fun o => φ (a, Function.update D x o)) (D x) = _
      by_cases hrest : (∀ x' ∈ xs, (D x').isSome) ∧ (∀ x' ∉ x :: xs, (D x').isNone)
      · have hf_none : φ (a, Function.update D x none) = ψA a / r ^ xs.length := by
          rw [hφ, ite_eq_left ⟨hrest.1, hrest.2, Option.isNone_none⟩]
        have hf_some : ∀ u : Y, φ (a, Function.update D x (some u)) = 0 := fun u => by
          rw [hφ]
          simp only [Option.isNone_some, Bool.false_eq_true, and_false, ↓reduceIte]
        cases hDx : D x with
        | none =>
          have hfalse : ¬ ((∀ x' ∈ x :: xs, (D x').isSome) ∧ (∀ x' ∉ x :: xs, (D x').isNone)) := by
            rintro ⟨h1, _⟩
            have := h1 x (List.mem_cons_self ..)
            simp [hDx] at this
          simp only [decomp1, hf_some, Finset.sum_const_zero, mul_zero, hfalse, ↓reduceIte]
        | some u =>
          have htrue : (∀ x' ∈ x :: xs, (D x').isSome) ∧ (∀ x' ∉ x :: xs, (D x').isNone) := by
            refine ⟨fun x' hx' => ?_, hrest.2⟩
            rcases List.mem_cons.mp hx' with rfl | hx'
            · simp [hDx]
            · exact hrest.1 x' hx'
          rw [ite_eq_left htrue]
          simp only [decomp1, hf_some, hf_none, Finset.sum_const_zero, mul_zero, sub_zero,
            zero_add, List.length_cons, pow_succ]
          have hc : (((1 / Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) = 1 / r := by
            simp [r]
          rw [hc]
          ring
      · have hzero : (fun o => φ (a, Function.update D x o)) = 0 := by
          funext o
          rw [hφ]
          have hnot : ¬ ((∀ x' ∈ xs, (D x').isSome) ∧ (∀ x' ∉ x :: xs, (D x').isNone) ∧ o.isNone) :=
            fun h => hrest ⟨h.1, h.2.1⟩
          rw [ite_eq_right hnot]
          rfl
        have hfalse : ¬ ((∀ x' ∈ x :: xs, (D x').isSome) ∧ (∀ x' ∉ x :: xs, (D x').isNone)) :=
          fun h => hrest ⟨fun x' hx' => h.1 x' (List.mem_cons_of_mem x hx'), h.2⟩
        rw [hzero, isUnitary_decomp1.map_zero, ite_eq_right hfalse]
        rfl

omit [Fintype A] [Fintype W] in
/-- **Initial state decompression (`decompAll_initState`)**:
`decompAll` maps `|ψ0⟩ ⊗ |emptyDB⟩` to the exact embedding of `stdInit ψ0` into `COState A X Y`. -/
theorem decompAll_initState (ψ0 : QState A) :
    decompAll (coInit (X := X) (Y := Y) ψ0) = embedStd (stdInit ψ0) := by
  have hsqrt : (Real.sqrt (Fintype.card Y : ℝ)) ^ Fintype.card X =
      Real.sqrt (Fintype.card (X → Y) : ℝ) := by
    rw [Fintype.card_fun, Nat.cast_pow, sqrt_pow_eq _ (Nat.cast_nonneg _)]
  funext ⟨a, D⟩
  rw [decompAll, decompList_coInit ψ0 _ (Finset.nodup_toList _) a D]
  have hlen : (Finset.univ : Finset X).toList.length = Fintype.card X := by
    rw [Finset.length_toList, Finset.card_univ]
  have hiff :
      ((∀ x ∈ (Finset.univ : Finset X).toList, (D x).isSome) ∧
        (∀ x ∉ (Finset.univ : Finset X).toList, (D x).isNone)) ↔
      (∀ x : X, (D x).isSome) := by
    simp
  simp only [hiff, hlen, embedStd, stdInit]
  split_ifs with h
  · congr 1
    exact_mod_cast hsqrt
  · rfl

/-! ### Intertwining `decompAll` with `compressedOracle` and `stdOracleOpt` -/

/-- Option-database version of the standard oracle on `COState (X × W) X Y`:
acts as `V x u` on `W` when `D x = some u`, and as the identity when `D x = none`. -/
def stdOracleOpt (V : X → Y → QState W → QState W)
    (ψ : QState (COState (X × W) X Y)) : QState (COState (X × W) X Y) :=
  fun s => match s.2 s.1.1 with
    | none => ψ s
    | some u => V s.1.1 u (fun w' => ψ ((s.1.1, w'), s.2)) s.1.2

omit [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] in
/-- `embedStd` intertwines `liftAdvStd` with `liftAdv`. -/
theorem liftAdv_embedStd {U : QState A → QState A} (hU : IsUnitary U)
    (ψ : QState (StdState A X Y)) :
    liftAdv U (embedStd ψ) = embedStd (liftAdvStd U ψ) := by
  funext ⟨a, D⟩
  by_cases h : ∀ x : X, (D x).isSome
  · simp [liftAdv, liftAdvStd, embedStd, h]
  · simp only [embedStd, h, ↓reduceDIte]
    have hzero : (fun a' => embedStd ψ (a', D)) = 0 := by
      funext a'
      simp [embedStd, h]
    change U (fun a' => embedStd ψ (a', D)) a = 0
    rw [hzero, hU.map_zero]
    rfl

omit [Fintype A] [DecidableEq X] [Fintype Y] [Nonempty Y] in
/-- `embedStd` intertwines `stdOracle V` with `stdOracleOpt V`. -/
theorem stdOracleOpt_embedStd {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (ψ : QState (StdState (X × W) X Y)) :
    stdOracleOpt V (embedStd ψ) = embedStd (stdOracle V ψ) := by
  funext ⟨⟨x, w⟩, D⟩
  by_cases h : ∀ x' : X, (D x').isSome
  · have hDx : D x = some ((D x).get (h x)) := (Option.some_get (h x)).symm
    have hL : (fun w' => embedStd ψ ((x, w'), D)) =
        fun w' => ψ ((x, w'), fun x' => (D x').get (h x')) := by
      funext w'
      unfold embedStd
      exact dite_eq_left h
    have hR : embedStd (stdOracle V ψ) ((x, w), D) =
        stdOracle V ψ ((x, w), fun x' => (D x').get (h x')) := by
      unfold embedStd
      exact dite_eq_left h
    rw [hR]
    unfold stdOracleOpt
    dsimp only
    rw [hDx]
    dsimp only
    rw [hL]
    rfl
  · have hR : embedStd (stdOracle V ψ) ((x, w), D) = 0 := by
      unfold embedStd
      exact dite_eq_right h
    rw [hR]
    unfold stdOracleOpt
    dsimp only
    cases hDx : D x with
    | none =>
      dsimp only
      unfold embedStd
      exact dite_eq_right h
    | some u =>
      dsimp only
      have hzero : (fun w' => embedStd ψ ((x, w'), D)) = 0 := by
        funext w'
        unfold embedStd
        exact dite_eq_right h
      rw [hzero, (hV x u).map_zero]
      rfl

omit [Fintype A] [Fintype X] [Fintype W] [Nonempty Y] in
/-- On a fixed query input `x`, `compressedOracle V` factors as
`decompAt x ∘ stdOracleOpt V ∘ decompAt x`. -/
private theorem compressedOracle_eq_decompAt_stdOracleOpt (V : X → Y → QState W → QState W)
    (ψ : QState (COState (X × W) X Y)) (x : X) (w : W) (D : X → Option Y) :
    compressedOracle V ψ ((x, w), D) =
      decompAt x (stdOracleOpt V (decompAt x ψ)) ((x, w), D) := by
  change decomp1 (fun o =>
      stdOracleFiber (V x)
        (decompFiber (fun p : W × Option Y => ψ ((x, p.1), Function.update D x p.2)))
        (w, o)) (D x) =
    decomp1 (fun o =>
      stdOracleOpt V (decompAt x ψ) ((x, w), Function.update D x o)) (D x)
  congr 1
  funext o
  cases o with
  | none =>
    simp [stdOracleFiber, decompFiber, stdOracleOpt, decompAt]
  | some u =>
    simp [stdOracleFiber, decompFiber, stdOracleOpt, decompAt]

omit [Fintype A] [Fintype X] [Nonempty Y] in
/-- For `x' ≠ x`, `decompAt x'` commutes with `stdOracleOpt V` on the `x`-query slice. -/
private theorem decompAt_stdOracleOpt_comm {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u)) {x x' : X} (hne : x' ≠ x)
    (ψ : QState (COState (X × W) X Y)) (w : W) (D : X → Option Y) :
    decompAt x' (stdOracleOpt V ψ) ((x, w), D) =
      stdOracleOpt V (decompAt x' ψ) ((x, w), D) := by
  have hne' : x ≠ x' := hne.symm
  cases hDx : D x with
  | none =>
    simp only [decompAt, stdOracleOpt, hDx]
    have hinner : (fun o => match Function.update D x' o x with
        | none => ψ ((x, w), Function.update D x' o)
        | some u => V x u (fun w' => ψ ((x, w'), Function.update D x' o)) w) =
        fun o => ψ ((x, w), Function.update D x' o) := by
      funext o
      simp [Function.update_of_ne hne', hDx]
    rw [hinner]
  | some u =>
    simp only [decompAt, stdOracleOpt, hDx]
    have hinner : (fun o => match Function.update D x' o x with
        | none => ψ ((x, w), Function.update D x' o)
        | some u' => V x u' (fun w' => ψ ((x, w'), Function.update D x' o)) w) =
        fun o => V x u (fun w' => ψ ((x, w'), Function.update D x' o)) w := by
      funext o
      simp [Function.update_of_ne hne', hDx]
    rw [hinner]
    exact decomp1_unitary_comm (hV x u) (fun w' o => ψ ((x, w'), Function.update D x' o)) (D x') w

omit [Fintype A] [Fintype X] [Nonempty Y] in
/-- For any list `l` not containing `x`, `decompList l` commutes with `stdOracleOpt V`
on the `x`-query slice. -/
private theorem decompList_stdOracleOpt_comm {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u)) (x : X) :
    ∀ (l : List X) (_hx : x ∉ l) (ψ : QState (COState (X × W) X Y)) (w : W) (D : X → Option Y),
      decompList l (stdOracleOpt V ψ) ((x, w), D) =
        stdOracleOpt V (decompList l ψ) ((x, w), D)
  | [], _, _, _, _ => rfl
  | x' :: xs, hx, ψ, w, D => by
      simp only [List.mem_cons, not_or] at hx
      have hne : x' ≠ x := Ne.symm hx.1
      have hxs : x ∉ xs := hx.2
      have hcongr : ∀ D', decompList xs (stdOracleOpt V ψ) ((x, w), D') =
          stdOracleOpt V (decompList xs ψ) ((x, w), D') :=
        fun D' => decompList_stdOracleOpt_comm hV x xs hxs ψ w D'
      calc decompList (x' :: xs) (stdOracleOpt V ψ) ((x, w), D)
          = decompAt x' (decompList xs (stdOracleOpt V ψ)) ((x, w), D) := rfl
        _ = decompAt x' (stdOracleOpt V (decompList xs ψ)) ((x, w), D) := by
            simp only [decompAt, hcongr]
        _ = stdOracleOpt V (decompAt x' (decompList xs ψ)) ((x, w), D) :=
            decompAt_stdOracleOpt_comm hV hne (decompList xs ψ) w D
        _ = stdOracleOpt V (decompList (x' :: xs) ψ) ((x, w), D) := rfl

omit [Fintype A] [Fintype X] [Fintype W] [Nonempty Y] in
private theorem decompList_congr_adv (l : List X) (a : A)
    {φ₁ φ₂ : QState (COState A X Y)} (h : ∀ D, φ₁ (a, D) = φ₂ (a, D)) (D : X → Option Y) :
    decompList l φ₁ (a, D) = decompList l φ₂ (a, D) := by
  induction l generalizing D with
  | nil => exact h D
  | cons x xs ih =>
    simp only [decompList, decompAt, ih]

omit [Fintype A] in
/-- **Oracle intertwining (`decompAll_compressedOracle`)**:
`decompAll` intertwines Zhandry's `compressedOracle V` with the standard option-database
oracle `stdOracleOpt V`. -/
theorem decompAll_compressedOracle {V : X → Y → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (ψ : QState (COState (X × W) X Y)) :
    decompAll (compressedOracle V ψ) = stdOracleOpt V (decompAll ψ) := by
  funext ⟨⟨x, w⟩, D⟩
  set rest := (Finset.univ.erase x).toList
  have hxnot : x ∉ rest := by simp [rest]
  have h1 : ∀ D', decompAt x (compressedOracle V ψ) ((x, w), D') =
      stdOracleOpt V (decompAt x ψ) ((x, w), D') := by
    intro D'
    have hinner : ∀ o, compressedOracle V ψ ((x, w), Function.update D' x o) =
        decompAt x (stdOracleOpt V (decompAt x ψ)) ((x, w), Function.update D' x o) :=
      fun o => compressedOracle_eq_decompAt_stdOracleOpt V ψ x w (Function.update D' x o)
    calc decompAt x (compressedOracle V ψ) ((x, w), D')
        = decompAt x (decompAt x (stdOracleOpt V (decompAt x ψ))) ((x, w), D') := by
          simp only [decompAt, hinner]
      _ = stdOracleOpt V (decompAt x ψ) ((x, w), D') := by
          rw [decompAt_involution]
  have h2 : decompAll (compressedOracle V ψ) ((x, w), D) =
      decompList rest (decompAt x (compressedOracle V ψ)) ((x, w), D) := by
    rw [decompAll_eq_decompAt_erase x, decompAt_decompList_comm]
  have h3 : decompAll ψ = decompList rest (decompAt x ψ) := by
    rw [decompAll_eq_decompAt_erase x, decompAt_decompList_comm]
  calc decompAll (compressedOracle V ψ) ((x, w), D)
      = decompList rest (decompAt x (compressedOracle V ψ)) ((x, w), D) := h2
    _ = decompList rest (stdOracleOpt V (decompAt x ψ)) ((x, w), D) :=
        decompList_congr_adv rest (x, w) h1 D
    _ = stdOracleOpt V (decompList rest (decompAt x ψ)) ((x, w), D) :=
        decompList_stdOracleOpt_comm hV x rest hxnot (decompAt x ψ) w D
    _ = stdOracleOpt V (decompAll ψ) ((x, w), D) := by rw [← h3]

end GlobalDecompression

/-! ## Part 3: Headline Equivalence Theorems (Zhandry Lemma 5) -/

section HeadlineEquivalence

variable {A X W Y : Type*} [Fintype A] [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y]
  [Nonempty Y]

omit [Fintype W] [Nonempty Y] in
/-- Measuring a predicate on an embedded standard-QROM state equals measuring its pullback
on the standard-QROM state itself. -/
theorem measProb_embedStd (ψ : QState (StdState A X Y))
    (P_std : StdState A X Y → Prop) [DecidablePred P_std]
    (P_co : COState A X Y → Prop) [DecidablePred P_co]
    (hP : ∀ a H, P_co (a, fun x => some (H x)) ↔ P_std (a, H)) :
    measProb P_co (embedStd ψ) = measProb P_std ψ := by
  classical
  rw [measProb, sqNorm, measProb, sqNorm]
  let emb : StdState A X Y → COState A X Y := fun s => (s.1, fun x => some (s.2 x))
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a₁, H₁⟩ ⟨a₂, H₂⟩ h
    simp only [emb, Prod.mk.injEq] at h
    refine Prod.ext h.1 ?_
    funext x
    have hx := congrFun h.2 x
    exact Option.some.inj hx
  have hsupp : ∀ s ∈ (Finset.univ : Finset (COState A X Y)),
      s ∉ Finset.univ.image emb → ‖proj P_co (embedStd ψ) s‖ ^ 2 = 0 := by
    rintro ⟨a, D⟩ _ hnot
    have hnotTot : ¬ ∀ x : X, (D x).isSome := by
      intro htot
      apply hnot
      rw [Finset.mem_image]
      refine ⟨(a, fun x => (D x).get (htot x)), Finset.mem_univ _, ?_⟩
      refine Prod.ext rfl ?_
      funext x
      exact Option.some_get (htot x)
    simp [proj, embedStd, hnotTot]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) hsupp,
    Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
  refine Finset.sum_congr rfl fun ⟨a, H⟩ _ => ?_
  have hiff := hP a H
  by_cases h1 : P_std (a, H)
  · have h2 : P_co (a, fun x => some (H x)) := hiff.mpr h1
    simp [emb, proj, h1, h2, embedStd_total]
  · have h2 : ¬ P_co (a, fun x => some (H x)) := fun hc => h1 (hiff.mp hc)
    simp [emb, proj, h1, h2]

omit [Fintype A] in
/-- Construct a compressed-oracle `QQueryAlgorithm` from initial state `ψ0`, adversary unitaries
`advU`, and query-answer unitaries `V`. -/
noncomputable def mkCOAlg
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    {advU : ℕ → QState (X × W) → QState (X × W)} (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × W)} (hψ0 : IsUnitState ψ0) :
    QQueryAlgorithm (X × W) X Y where
  init := coInit ψ0
  hInitUnit := isUnitState_coInit hψ0
  hInitEmpty := coInit_support_emptyDB ψ0
  advU := advU
  hAdvU := hAdvU
  oracleU := fun _ => compressedOracle V
  hOracleU := fun _ => isUnitary_compressedOracle hV

omit [Fintype A] in
/-- **Core State Equivalence Theorem (`decompAll_runAlg_eq_embedStd`)**:
For any `Q`-query compressed-oracle algorithm `coAlg` initialized at `coInit ψ0` with oracle
`compressedOracle V`, applying `decompAll` after `q` queries yields the exact embedding of the
purified standard-QROM state `stdRun coAlg.advU V ψ0 q`. -/
theorem decompAll_runAlg_eq_embedStd
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (coAlg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, coAlg.oracleU k = compressedOracle V)
    (ψ0 : QState (X × W)) (hInit : coAlg.init = coInit ψ0) :
    ∀ q : ℕ, decompAll (runAlg coAlg q) = embedStd (stdRun coAlg.advU V ψ0 q)
  | 0 => by
      simp only [runAlg, stdRun, hInit]
      exact decompAll_initState ψ0
  | q + 1 => by
      simp only [runAlg, stdRun, hO q]
      rw [decompAll_compressedOracle hV, decompAll_liftAdv (coAlg.hAdvU q),
        decompAll_runAlg_eq_embedStd hV coAlg hO ψ0 hInit q,
        liftAdv_embedStd (coAlg.hAdvU q), stdOracleOpt_embedStd hV]

omit [Fintype A] in
/-- **Joint Standard-QROM vs Compressed-Oracle Equivalence (`stdQro_eq_compressedOracle_joint`)**:
For any joint adversary+oracle predicate `P_std` and compressed-oracle predicate `P_co`
agreeing on total databases, the average acceptance probability over a uniform random oracle
`H : X → Y` equals `measProb P_co (decompAll (runAlg coAlg q))`. -/
theorem stdQro_eq_compressedOracle_joint
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (coAlg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, coAlg.oracleU k = compressedOracle V)
    (ψ0 : QState (X × W)) (hInit : coAlg.init = coInit ψ0)
    (q : ℕ)
    (P_std : StdState (X × W) X Y → Prop) [DecidablePred P_std]
    (P_co : COState (X × W) X Y → Prop) [DecidablePred P_co]
    (hP : ∀ a H, P_co (a, fun x => some (H x)) ↔ P_std (a, H)) :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y, measProb (fun a => P_std (a, H)) (runWithOracle H coAlg.advU V ψ0 q) =
      measProb P_co (decompAll (runAlg coAlg q)) := by
  rw [← measProb_stdRun_eq_avg_joint coAlg.hAdvU hV ψ0 q P_std,
    decompAll_runAlg_eq_embedStd hV coAlg hO ψ0 hInit q,
    measProb_embedStd _ P_std P_co hP]

omit [Fintype A] in
/-- **Zhandry Lemma 5 — Adversary Output Equivalence (`stdQro_eq_compressedOracle_advProb`)**:
For any adversary-register predicate `P : X × W → Prop`, the uniform average Born-rule
probability over all classical random oracles `H : X → Y` equals
`measProb (fun s => P s.1) (decompAll (runAlg coAlg q))`. -/
theorem stdQro_eq_compressedOracle_advProb
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (coAlg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, coAlg.oracleU k = compressedOracle V)
    (ψ0 : QState (X × W)) (hInit : coAlg.init = coInit ψ0)
    (q : ℕ)
    (P : X × W → Prop) [DecidablePred P] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y, measProb P (runWithOracle H coAlg.advU V ψ0 q) =
      measProb (fun s => P s.1) (decompAll (runAlg coAlg q)) :=
  stdQro_eq_compressedOracle_joint hV coAlg hO ψ0 hInit q
    (fun s => P s.1) (fun s => P s.1) (fun _ _ => Iff.rfl)

omit [Fintype A] in
/-- **Direct Compressed-Oracle Adversary Output Equivalence (`stdQro_eq_compressedOracle_advProb_co`)**:
Since `decompAll` preserves adversary-register measurement probabilities, the standard-QROM
average probability equals `measProb (fun s => P s.1) (runAlg coAlg q)` directly, with no
decompression needed at measurement time. -/
theorem stdQro_eq_compressedOracle_advProb_co
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (coAlg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, coAlg.oracleU k = compressedOracle V)
    (ψ0 : QState (X × W)) (hInit : coAlg.init = coInit ψ0)
    (q : ℕ)
    (P : X × W → Prop) [DecidablePred P] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y, measProb P (runWithOracle H coAlg.advU V ψ0 q) =
      measProb (fun s => P s.1) (runAlg coAlg q) := by
  rw [stdQro_eq_compressedOracle_advProb hV coAlg hO ψ0 hInit q P, measProb_adv_decompAll]

/-- Concatenate `Q` adversary steps followed by verifier steps into a single schedule. -/
def combinedSteps {S : Type*} (Q : ℕ) (advU verU : ℕ → QState S → QState S) :
    ℕ → QState S → QState S :=
  fun k => if k < Q then advU k else verU (k - Q)

omit [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] in
theorem isUnitary_combinedSteps (Q : ℕ)
    {advU verU : ℕ → QState A → QState A}
    (hAdvU : ∀ k, IsUnitary (advU k)) (hVerU : ∀ k, IsUnitary (verU k)) :
    ∀ k, IsUnitary (combinedSteps Q advU verU k) := by
  intro k
  unfold combinedSteps
  split_ifs
  · exact hAdvU k
  · exact hVerU (k - Q)

omit [Fintype A] [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] in
private theorem runWithOracle_combinedSteps_prefix (H : X → Y) (Q : ℕ)
    (advU verU : ℕ → QState (X × W) → QState (X × W))
    (V : X → Y → QState W → QState W) (ψ0 : QState (X × W)) :
    ∀ q ≤ Q, runWithOracle H (combinedSteps Q advU verU) V ψ0 q =
      runWithOracle H advU V ψ0 q
  | 0, _ => rfl
  | q + 1, hq => by
      have hlt : q < Q := hq
      have hle : q ≤ Q := Nat.le_of_succ_le hq
      simp only [runWithOracle, combinedSteps, hlt, ↓reduceIte,
        runWithOracle_combinedSteps_prefix H Q advU verU V ψ0 q hle]

omit [Fintype A] [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] in
/-- Running `combinedSteps Q advU verU` for `Q + Nv` queries against `H` equals running the
adversary `advU` for `Q` queries followed by the verifier `verU` for `Nv` queries against
the same oracle `H`. -/
theorem runWithOracle_combinedSteps (H : X → Y) (Q : ℕ)
    (advU verU : ℕ → QState (X × W) → QState (X × W))
    (V : X → Y → QState W → QState W) (ψ0 : QState (X × W)) :
    ∀ Nv : ℕ,
      runWithOracle H (combinedSteps Q advU verU) V ψ0 (Q + Nv) =
        runWithOracle H verU V (runWithOracle H advU V ψ0 Q) Nv
  | 0 =>
      runWithOracle_combinedSteps_prefix H Q advU verU V ψ0 Q le_rfl
  | Nv + 1 => by
      have hnotlt : ¬ (Q + Nv < Q) := Nat.not_lt.mpr (Nat.le_add_right Q Nv)
      have hsub : (Q + Nv) - Q = Nv := Nat.add_sub_cancel_left Q Nv
      change (let ψ' := combinedSteps Q advU verU (Q + Nv)
                (runWithOracle H (combinedSteps Q advU verU) V ψ0 (Q + Nv))
              fun p : X × W => V p.1 (H p.1) (fun w' => ψ' (p.1, w')) p.2) =
        (let ψ' := verU Nv (runWithOracle H verU V (runWithOracle H advU V ψ0 Q) Nv)
         fun p : X × W => V p.1 (H p.1) (fun w' => ψ' (p.1, w')) p.2)
      simp only [combinedSteps, hnotlt, ↓reduceIte, hsub,
        runWithOracle_combinedSteps H Q advU verU V ψ0 Nv]

omit [Fintype A] in
/-- **Adversary + Verifier Standard-QROM vs Compressed-Oracle Equivalence
(`stdQro_verifier_eq_compressedOracle`)**:
Running a `Q`-query adversary `advU` followed by an `Nv`-query verifier `verU` against a
uniform random oracle `H : X → Y` gives the exact same acceptance probability as running the
combined `(Q + Nv)`-query algorithm on Zhandry's `compressedOracle V`. -/
theorem stdQro_verifier_eq_compressedOracle
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    {advU verU : ℕ → QState (X × W) → QState (X × W)}
    (hAdvU : ∀ k, IsUnitary (advU k)) (hVerU : ∀ k, IsUnitary (verU k))
    {ψ0 : QState (X × W)} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (Accept : X × W → Prop) [DecidablePred Accept] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y, measProb Accept
        (runWithOracle H verU V (runWithOracle H advU V ψ0 Q) Nv) =
      measProb (fun s => Accept s.1)
        (runAlg (mkCOAlg hV (isUnitary_combinedSteps Q hAdvU hVerU) hψ0) (Q + Nv)) := by
  have hcomb : ∀ H : X → Y,
      runWithOracle H verU V (runWithOracle H advU V ψ0 Q) Nv =
        runWithOracle H (combinedSteps Q advU verU) V ψ0 (Q + Nv) :=
    fun H => (runWithOracle_combinedSteps H Q advU verU V ψ0 Nv).symm
  simp_rw [hcomb]
  exact stdQro_eq_compressedOracle_advProb_co hV
    (mkCOAlg hV (isUnitary_combinedSteps Q hAdvU hVerU) hψ0) (fun _ => rfl) ψ0 rfl
    (Q + Nv) Accept

omit [Fintype A] in
/-- Variant of `stdQro_verifier_eq_compressedOracle` allowing an additional final unitary
post-processing step `verFinal` on `X × W` after the `Nv` verifier queries. -/
theorem stdQro_verifier_final_eq_compressedOracle
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    {advU verU : ℕ → QState (X × W) → QState (X × W)}
    (hAdvU : ∀ k, IsUnitary (advU k)) (hVerU : ∀ k, IsUnitary (verU k))
    {verFinal : QState (X × W) → QState (X × W)} (hFinal : IsUnitary verFinal)
    {ψ0 : QState (X × W)} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (Accept : X × W → Prop) [DecidablePred Accept] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y, measProb Accept
        (verFinal (runWithOracle H verU V (runWithOracle H advU V ψ0 Q) Nv)) =
      measProb (fun s => Accept s.1)
        (liftAdv verFinal
          (runAlg (mkCOAlg hV (isUnitary_combinedSteps Q hAdvU hVerU) hψ0) (Q + Nv))) := by
  set coAlg := mkCOAlg hV (isUnitary_combinedSteps Q hAdvU hVerU) hψ0
  have hstate : decompAll (liftAdv verFinal (runAlg coAlg (Q + Nv))) =
      embedStd (liftAdvStd verFinal (stdRun (combinedSteps Q advU verU) V ψ0 (Q + Nv))) := by
    rw [decompAll_liftAdv hFinal,
      decompAll_runAlg_eq_embedStd hV coAlg (fun _ => rfl) ψ0 rfl (Q + Nv),
      liftAdv_embedStd hFinal]
    rfl
  have hmeas_co : measProb (fun s => Accept s.1) (liftAdv verFinal (runAlg coAlg (Q + Nv))) =
      measProb (fun s => Accept s.1)
        (liftAdvStd verFinal (stdRun (combinedSteps Q advU verU) V ψ0 (Q + Nv))) := by
    rw [← measProb_adv_decompAll, hstate,
      measProb_embedStd _ (fun s => Accept s.1) (fun s => Accept s.1) (fun _ _ => Iff.rfl)]
  rw [hmeas_co]
  set M : ℝ := (Fintype.card (X → Y) : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hsqMpos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
  have hpt : ∀ (a : X × W) (H : X → Y),
      liftAdvStd verFinal (stdRun (combinedSteps Q advU verU) V ψ0 (Q + Nv)) (a, H) =
        verFinal (runWithOracle H verU V (runWithOracle H advU V ψ0 Q) Nv) a /
          ((Real.sqrt M : ℝ) : ℂ) := by
    intro a H
    set c : ℂ := ((Real.sqrt M : ℝ) : ℂ)⁻¹
    have hfn : (fun a' => stdRun (combinedSteps Q advU verU) V ψ0 (Q + Nv) (a', H)) =
        c • runWithOracle H verU V (runWithOracle H advU V ψ0 Q) Nv := by
      funext a'
      rw [stdRun_apply (isUnitary_combinedSteps Q hAdvU hVerU) hV ψ0 (Q + Nv) a' H,
        runWithOracle_combinedSteps H Q advU verU V ψ0 Nv, div_eq_inv_mul]
      rfl
    change verFinal (fun a' => stdRun (combinedSteps Q advU verU) V ψ0 (Q + Nv) (a', H)) a = _
    rw [hfn, hFinal.map_smul, div_eq_inv_mul]
    rfl
  rw [measProb, sqNorm, Fintype.sum_prod_type_right, Finset.mul_sum]
  symm
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [measProb, sqNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hA : Accept a
  · simp only [proj, hA, ↓reduceIte, hpt a H]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqMpos, div_pow,
      Real.sq_sqrt hMpos.le, one_div_mul_eq_div]
  · simp [proj, hA]

end HeadlineEquivalence

end CertiFri.Qrom
