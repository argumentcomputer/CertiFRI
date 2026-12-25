import CryptixProofs.CertiFRI.Qrom.CompressedOracle

/-!
# Equivalence of Standard QROM and Zhandry's Compressed-Oracle QROM (Lemma 5)

This module proves the exact equivalence between the standard Quantum Random Oracle Model
(uniform superposition over all classical oracles `H : X → Y`) and Zhandry's compressed-oracle
model (`Cryptix.CertiFRI.Qrom.compressedOracle`) formalized in `CryptixProofs.CertiFRI.Qrom.CompressedOracle`.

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

namespace Cryptix.CertiFRI.Qrom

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

/-- `stdRun` preserves unit norm for any unitary adversary and oracle. -/
theorem isUnitState_stdRun
    {advU : ℕ → QState (X × W) → QState (X × W)} (hAdvU : ∀ k, IsUnitary (advU k))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    {ψ0 : QState (X × W)} (hψ0 : IsUnitState ψ0) :
    ∀ q : ℕ, IsUnitState (stdRun advU V ψ0 q)
  | 0 => isUnitState_stdInit hψ0
  | q + 1 =>
      (isUnitary_stdOracle hV).preserve_unit
        ((isUnitary_liftAdvStd (hAdvU q)).preserve_unit
          (isUnitState_stdRun hAdvU hV hψ0 q))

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

/-! ## Part 4: Zhandry's Recording Lemma (CRYPTO 2019 Lemma 5 / CMS19 Lemma 4.2)

For any standard-QROM state `φ_std` and its compressed-oracle counterpart `ψ_co` satisfying
`decompAll ψ_co = embedStd φ_std`, if the adversary/verifier register records a classical
query-answer transcript `tr : A → Fin Nv → Option (X × Y)` that is consistent with the
standard random oracle `H` on the support of `φ_std` (`tr a k = some (x, y) → H x = y`), then
the probability in `ψ_co` that ANY recorded entry `(x, y)` fails to appear in the compressed
database `D` (`D x ≠ some y`) is at most `2 * Nv / |Y|`.

The single-slot bound `(2 / |Y|)` is exact up to the `-1 / |Y| ^ 2` term: on a single
coordinate `x`, `decomp1` maps `α |some y⟩` to `(1 - 1 / |Y|) α |some y⟩` plus orthogonal
mass `((2 / |Y|) - 1 / |Y| ^ 2) ‖α‖ ^ 2 ≤ (2 / |Y|) ‖α‖ ^ 2` on `o ≠ some y`.
-/

section RecordingLemma

variable {A X Y : Type*} [Fintype A] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- Single-coordinate recording bound for `decomp1`: if `f : QState (Option Y)` is supported
purely on `some y`, then `decomp1 f` places squared norm at most `(2 / |Y|) * sqNorm f` on
all outcomes `o ≠ some y`. -/
theorem sqNorm_decomp1_ne_some (y : Y) (f : QState (Option Y))
    (hf : ∀ o : Option Y, o ≠ some y → f o = 0) :
    letI := Classical.decEq Y
    ∑ o : Option Y, (if o ≠ some y then ‖decomp1 f o‖ ^ 2 else 0) ≤
      (2 / (Fintype.card Y : ℝ)) * sqNorm f := by
  classical
  set N : ℝ := (Fintype.card Y : ℝ)
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hNge1
  have hsum_some : ∑ v : Y, f (some v) = f (some y) := by
    rw [Finset.sum_eq_single y]
    · intro v _ hne
      exact hf (some v) (fun h => hne (Option.some.inj h))
    · intro h; exact absurd (Finset.mem_univ y) h
  have hf_none : f none = 0 := hf none (by simp)
  have hsq_f : sqNorm f = ‖f (some y)‖ ^ 2 := by
    rw [sqNorm, Fintype.sum_option, hf_none, norm_zero, zero_pow two_ne_zero, zero_add]
    rw [Finset.sum_eq_single y]
    · intro v _ hne
      rw [hf (some v) (fun h => hne (Option.some.inj h)), norm_zero, zero_pow two_ne_zero]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hval : decomp1 f (some y) = (((1 - 1 / N) : ℝ) : ℂ) * f (some y) := by
    simp only [decomp1, hsum_some, hf_none, mul_zero, add_zero, N]
    push_cast
    ring
  have h1sub : 0 ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one hNpos]
    exact hNge1
  have hnorm_y : ‖decomp1 f (some y)‖ ^ 2 = (1 - 1 / N) ^ 2 * ‖f (some y)‖ ^ 2 := by
    rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1sub, mul_pow]
  have htot : sqNorm (decomp1 f) =
      ‖decomp1 f (some y)‖ ^ 2 +
        ∑ o : Option Y, (if o ≠ some y then ‖decomp1 f o‖ ^ 2 else 0) := by
    rw [sqNorm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (some y))]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext o
    simp [Finset.mem_erase, Finset.mem_filter]
  have hpres := isUnitary_decomp1.preserve_sqNorm f
  rw [htot, hnorm_y, hsq_f] at hpres
  have hsq_ne : ∑ o : Option Y, (if o ≠ some y then ‖decomp1 f o‖ ^ 2 else 0) =
      (2 / N - (1 / N) ^ 2) * ‖f (some y)‖ ^ 2 := by
    calc ∑ o : Option Y, (if o ≠ some y then ‖decomp1 f o‖ ^ 2 else 0)
        = ‖f (some y)‖ ^ 2 - (1 - 1 / N) ^ 2 * ‖f (some y)‖ ^ 2 := by linarith
      _ = (2 / N - (1 / N) ^ 2) * ‖f (some y)‖ ^ 2 := by ring
  rw [hsq_ne, hsq_f]
  have hcoef : 2 / N - (1 / N) ^ 2 ≤ 2 / N := by
    nlinarith [sq_nonneg (1 / N)]
  exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

omit [Fintype A] [Fintype X] in
/-- Applying `decompList l` for a list `l` not containing `x` preserves a fixed support
constraint `D x = o₀` on the `a`-slice. -/
private theorem decompList_preserves_coord_support (a : A) (x : X) (o₀ : Option Y) :
    ∀ (l : List X) (_hx : x ∉ l) {Φ : QState (COState A X Y)},
      (∀ D, Φ (a, D) ≠ 0 → D x = o₀) →
      ∀ D, decompList l Φ (a, D) ≠ 0 → D x = o₀
  | [], _, _, hΦ, D, hne => hΦ D hne
  | x' :: xs, hx, Φ, hΦ, D, hne => by
      simp only [List.mem_cons, not_or] at hx
      have hxs : ∀ D', decompList xs Φ (a, D') ≠ 0 → D' x = o₀ :=
        decompList_preserves_coord_support a x o₀ xs hx.2 hΦ
      have hex : ∃ o : Option Y, decompList xs Φ (a, Function.update D x' o) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : (fun o => decompList xs Φ (a, Function.update D x' o)) = 0 := by
          funext o; exact hall o
        apply hne
        change decomp1 (fun o => decompList xs Φ (a, Function.update D x' o)) (D x') = 0
        rw [hzero, isUnitary_decomp1.map_zero]
        rfl
      obtain ⟨o, ho⟩ := hex
      have := hxs (Function.update D x' o) ho
      rwa [Function.update_of_ne hx.1] at this

/-- Equivalence splitting `X → Option Y` at a single coordinate `x`. -/
private def dbAtEquiv (X Y : Type*) [DecidableEq X] (x : X) :
    (X → Option Y) ≃ ({x' : X // x' ≠ x} → Option Y) × Option Y where
  toFun D := ⟨fun x' => D x'.1, D x⟩
  invFun p := extendDB x p.1 p.2
  left_inv D := by
    funext x'
    simp only [extendDB]
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv := by
    rintro ⟨D_rest, o⟩
    refine Prod.ext ?_ (extendDB_self x D_rest o)
    funext ⟨x', hx'⟩
    simp [extendDB, hx']

omit [Fintype A] in
/-- `decompAt x` preserves the squared norm of each fixed `a`-slice `∑ D, ‖Φ (a, D)‖ ^ 2`. -/
private theorem sqNorm_slice_decompAt (x : X) (a : A) (Φ : QState (COState A X Y)) :
    ∑ D : X → Option Y, ‖decompAt x Φ (a, D)‖ ^ 2 = ∑ D : X → Option Y, ‖Φ (a, D)‖ ^ 2 := by
  rw [← Equiv.sum_comp (dbAtEquiv X Y x).symm, ← Equiv.sum_comp (dbAtEquiv X Y x).symm]
  simp only [Fintype.sum_prod_type, dbAtEquiv, Equiv.coe_fn_symm_mk]
  refine Finset.sum_congr rfl fun D_rest _ => ?_
  have hfib : ∀ o : Option Y,
      decompAt x Φ (a, extendDB x D_rest o) =
        decomp1 (fun o' => Φ (a, extendDB x D_rest o')) o := fun o => by
    simp only [decompAt, extendDB_self, update_extendDB]
  simp_rw [hfib]
  exact isUnitary_decomp1.preserve_sqNorm (fun o => Φ (a, extendDB x D_rest o))

omit [Fintype A] in
/-- `decompList l` preserves the squared norm of each fixed `a`-slice `∑ D, ‖Φ (a, D)‖ ^ 2`. -/
private theorem sqNorm_slice_decompList (a : A) :
    ∀ (l : List X) (Φ : QState (COState A X Y)),
      ∑ D : X → Option Y, ‖decompList l Φ (a, D)‖ ^ 2 = ∑ D : X → Option Y, ‖Φ (a, D)‖ ^ 2
  | [], _ => rfl
  | x :: xs, Φ => by
      simp only [decompList]
      rw [sqNorm_slice_decompAt x a, sqNorm_slice_decompList a xs Φ]

omit [Fintype A] [Nonempty Y] in
/-- For each fixed `a`, `embedStd φ_std` has the exact same slice squared norm as `φ_std`. -/
private theorem sqNorm_slice_embedStd (a : A) (φ_std : QState (StdState A X Y)) :
    ∑ D : X → Option Y, ‖embedStd φ_std (a, D)‖ ^ 2 = ∑ H : X → Y, ‖φ_std (a, H)‖ ^ 2 := by
  classical
  let emb : (X → Y) → (X → Option Y) := fun H x => some (H x)
  have hemb_inj : Function.Injective emb := by
    intro H₁ H₂ h
    funext x
    exact Option.some.inj (congrFun h x)
  have hsupp : ∀ D ∈ (Finset.univ : Finset (X → Option Y)),
      D ∉ Finset.univ.image emb → ‖embedStd φ_std (a, D)‖ ^ 2 = 0 := by
    intro D _ hnot
    have hnotTot : ¬ ∀ x : X, (D x).isSome := by
      intro htot
      apply hnot
      rw [Finset.mem_image]
      refine ⟨fun x => (D x).get (htot x), Finset.mem_univ _, ?_⟩
      funext x
      exact Option.some_get (htot x)
    simp [embedStd, hnotTot]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) hsupp,
    Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
  refine Finset.sum_congr rfl fun H _ => ?_
  simp [emb, embedStd_total]

/-- **Single-slot Zhandry Recording Lemma (`zhandry_recording_error_single`)**:
if `decompAll ψ_co = embedStd φ_std` and on the support of `φ_std` any recorded pair
`qAt a = some (x, y)` satisfies `H x = y`, then the compressed-oracle probability that `E s.1`
holds while `(x, y)` is not recorded in `s.2` (`s.2 x ≠ some y`) is at most
`(2 / |Y|) * measProb (fun s => E s.1) φ_std`. -/
theorem zhandry_recording_error_single
    {φ_std : QState (StdState A X Y)} {ψ_co : QState (COState A X Y)}
    (hEq : decompAll ψ_co = embedStd φ_std)
    (qAt : A → Option (X × Y))
    (hCons : ∀ (a : A) (H : X → Y), φ_std (a, H) ≠ 0 →
      ∀ (p : X × Y), qAt a = some p → H p.1 = p.2)
    (E : A → Prop) [DecidablePred E]
    [DecidablePred (fun s : COState A X Y =>
      E s.1 ∧ ∃ p, qAt s.1 = some p ∧ s.2 p.1 ≠ some p.2)] :
    measProb (fun s : COState A X Y =>
        E s.1 ∧ ∃ p, qAt s.1 = some p ∧ s.2 p.1 ≠ some p.2) ψ_co ≤
      (2 / (Fintype.card Y : ℝ)) * measProb (fun s => E s.1) φ_std := by
  classical
  have hψ : ψ_co = decompAll (embedStd φ_std) := by
    rw [← hEq, decompAll_involution]
  rw [measProb, sqNorm, Fintype.sum_prod_type, measProb, sqNorm, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hEa : E a
  · cases hq : qAt a with
    | none =>
      have hzero : ∀ D : X → Option Y,
          ‖proj (fun s : COState A X Y =>
            E s.1 ∧ ∃ p, qAt s.1 = some p ∧ s.2 p.1 ≠ some p.2) ψ_co (a, D)‖ ^ 2 = 0 := by
        intro D
        simp [proj, hq]
      simp_rw [hzero, Finset.sum_const_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    | some p =>
      rcases p with ⟨x, y⟩
      set rest := (Finset.univ.erase x).toList
      set φ₁ : QState (COState A X Y) := decompList rest (embedStd φ_std)
      have hψ_at : ∀ D, ψ_co (a, D) = decompAt x φ₁ (a, D) := fun D => by
        rw [hψ, decompAll_eq_decompAt_erase x]
      have hsupp_emb : ∀ D, embedStd φ_std (a, D) ≠ 0 → D x = some y := by
        intro D hne
        by_cases htot : ∀ x' : X, (D x').isSome
        · have hne' : φ_std (a, fun x' => (D x').get (htot x')) ≠ 0 := by
            simpa [embedStd, htot] using hne
          have hHx : (D x).get (htot x) = y := hCons a _ hne' (x, y) hq
          rw [← hHx, Option.some_get]
        · exfalso
          exact hne (by simp [embedStd, htot])
      have hsupp_φ₁ : ∀ D, φ₁ (a, D) ≠ 0 → D x = some y :=
        decompList_preserves_coord_support a x (some y) rest (by simp [rest]) hsupp_emb
      have hlhs :
          (∑ D : X → Option Y,
            ‖proj (fun s : COState A X Y =>
              E s.1 ∧ ∃ p', qAt s.1 = some p' ∧ s.2 p'.1 ≠ some p'.2) ψ_co (a, D)‖ ^ 2) =
          ∑ D : X → Option Y, (if D x ≠ some y then ‖decompAt x φ₁ (a, D)‖ ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun D _ => ?_
        by_cases hDx : D x ≠ some y
        · simp [proj, hEa, hq, hDx, hψ_at]
        · simp [proj, hEa, hq, hDx]
      have hrhs :
          (∑ H : X → Y, ‖proj (fun s : StdState A X Y => E s.1) φ_std (a, H)‖ ^ 2) =
            ∑ D : X → Option Y, ‖φ₁ (a, D)‖ ^ 2 := by
        have hEsum : (∑ H : X → Y, ‖proj (fun s : StdState A X Y => E s.1) φ_std (a, H)‖ ^ 2) =
            ∑ H : X → Y, ‖φ_std (a, H)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun H _ => by simp [proj, hEa]
        rw [hEsum, ← sqNorm_slice_embedStd a φ_std, ← sqNorm_slice_decompList a rest (embedStd φ_std)]
      rw [hlhs, hrhs]
      rw [← Equiv.sum_comp (dbAtEquiv X Y x).symm, ← Equiv.sum_comp (dbAtEquiv X Y x).symm]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun D_rest _ => ?_
      have hfib : ∀ o : Option Y,
          decompAt x φ₁ (a, extendDB x D_rest o) =
            decomp1 (fun o' => φ₁ (a, extendDB x D_rest o')) o := fun o => by
        simp only [decompAt, extendDB_self, update_extendDB]
      have hlhs_f :
          (∑ o : Option Y,
              if (dbAtEquiv X Y x).symm (D_rest, o) x ≠ some y then
                ‖decompAt x φ₁ (a, (dbAtEquiv X Y x).symm (D_rest, o))‖ ^ 2
              else 0) =
          ∑ o : Option Y,
              if o ≠ some y then ‖decomp1 (fun o' => φ₁ (a, extendDB x D_rest o')) o‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun o _ => ?_
        change (if extendDB x D_rest o x ≠ some y then
            ‖decompAt x φ₁ (a, extendDB x D_rest o)‖ ^ 2 else 0) = _
        by_cases ho : o ≠ some y
        · have ho' : extendDB x D_rest o x ≠ some y := by rwa [extendDB_self]
          rw [ite_eq_left ho', ite_eq_left ho, hfib]
        · have ho' : ¬ extendDB x D_rest o x ≠ some y := by rwa [extendDB_self]
          rw [ite_eq_right ho', ite_eq_right ho]
      rw [hlhs_f]
      exact sqNorm_decomp1_ne_some y (fun o => φ₁ (a, extendDB x D_rest o)) fun o ho => by
        by_contra hne
        have := hsupp_φ₁ (extendDB x D_rest o) hne
        rw [extendDB_self] at this
        exact ho this
  · simp [proj, hEa]

/-- **Multi-slot Zhandry Recording Lemma (`zhandry_recording_error_bound`)**:
if `decompAll ψ_co = embedStd φ_std` and on the support of `φ_std` every entry `(x, y)` in
the `Nv`-slot transcript `tr a : Fin Nv → Option (X × Y)` satisfies `H x = y`, then the
compressed-oracle probability that `E s.1` holds while ANY transcript entry `(x, y)` fails to
be recorded in `s.2` (`s.2 x ≠ some y`) is at most
`(2 * Nv / |Y|) * measProb (fun s => E s.1) φ_std`. -/
theorem zhandry_recording_error_bound
    {Nv : ℕ} {φ_std : QState (StdState A X Y)} {ψ_co : QState (COState A X Y)}
    (hEq : decompAll ψ_co = embedStd φ_std)
    (tr : A → Fin Nv → Option (X × Y))
    (hCons : ∀ (a : A) (H : X → Y), φ_std (a, H) ≠ 0 →
      ∀ (k : Fin Nv) (p : X × Y), tr a k = some p → H p.1 = p.2)
    (E : A → Prop) [DecidablePred E]
    [DecidablePred (fun s : COState A X Y =>
      E s.1 ∧ ∃ (k : Fin Nv) (p : X × Y), tr s.1 k = some p ∧ s.2 p.1 ≠ some p.2)] :
    measProb (fun s : COState A X Y =>
        E s.1 ∧ ∃ (k : Fin Nv) (p : X × Y), tr s.1 k = some p ∧ s.2 p.1 ≠ some p.2) ψ_co ≤
      (2 * (Nv : ℝ) / (Fintype.card Y : ℝ)) * measProb (fun s => E s.1) φ_std := by
  classical
  have hunion :
      measProb (fun s : COState A X Y =>
          E s.1 ∧ ∃ (k : Fin Nv) (p : X × Y), tr s.1 k = some p ∧ s.2 p.1 ≠ some p.2) ψ_co ≤
        ∑ k : Fin Nv,
          measProb (fun s : COState A X Y =>
            E s.1 ∧ ∃ p : X × Y, tr s.1 k = some p ∧ s.2 p.1 ≠ some p.2) ψ_co := by
    simp only [measProb, sqNorm]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h : E s.1 ∧ ∃ (k : Fin Nv) (p : X × Y), tr s.1 k = some p ∧ s.2 p.1 ≠ some p.2
    · obtain ⟨hE, k₀, p, htk, hne⟩ := h
      have h1 : E s.1 ∧ ∃ p' : X × Y, tr s.1 k₀ = some p' ∧ s.2 p'.1 ≠ some p'.2 :=
        ⟨hE, p, htk, hne⟩
      have h2 : E s.1 ∧ ∃ (k : Fin Nv) (p' : X × Y), tr s.1 k = some p' ∧ s.2 p'.1 ≠ some p'.2 :=
        ⟨hE, k₀, p, htk, hne⟩
      have hterm :
          ‖proj (fun s' : COState A X Y =>
            E s'.1 ∧ ∃ p' : X × Y, tr s'.1 k₀ = some p' ∧ s'.2 p'.1 ≠ some p'.2) ψ_co s‖ ^ 2 =
          ‖ψ_co s‖ ^ 2 := by
        rw [proj, ite_eq_left h1]
      have hle : ‖ψ_co s‖ ^ 2 ≤
          ∑ k : Fin Nv,
            ‖proj (fun s' : COState A X Y =>
              E s'.1 ∧ ∃ p' : X × Y, tr s'.1 k = some p' ∧ s'.2 p'.1 ≠ some p'.2) ψ_co s‖ ^ 2 := by
        rw [← hterm]
        exact Finset.single_le_sum
          (f := fun k : Fin Nv =>
            ‖proj (fun s' : COState A X Y =>
              E s'.1 ∧ ∃ p' : X × Y, tr s'.1 k = some p' ∧ s'.2 p'.1 ≠ some p'.2) ψ_co s‖ ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ k₀)
      rw [proj, ite_eq_left h2]
      exact hle
    · simp only [proj, h, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc measProb (fun s : COState A X Y =>
          E s.1 ∧ ∃ (k : Fin Nv) (p : X × Y), tr s.1 k = some p ∧ s.2 p.1 ≠ some p.2) ψ_co
      ≤ ∑ k : Fin Nv,
          measProb (fun s : COState A X Y =>
            E s.1 ∧ ∃ p : X × Y, tr s.1 k = some p ∧ s.2 p.1 ≠ some p.2) ψ_co := hunion
    _ ≤ ∑ _k : Fin Nv, (2 / (Fintype.card Y : ℝ)) * measProb (fun s => E s.1) φ_std :=
        Finset.sum_le_sum fun k _ =>
          zhandry_recording_error_single hEq (fun a => tr a k)
            (fun a H hne p hp => hCons a H hne k p hp) E
    _ = (2 * (Nv : ℝ) / (Fintype.card Y : ℝ)) * measProb (fun s => E s.1) φ_std := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Recording-split corollary (`zhandry_recording_split_bound`)**: under the hypotheses of
`zhandry_recording_error_bound` plus `IsUnitState φ_std`, if `Good s` holds whenever `E s.1`
holds and every recorded transcript entry `(x, y)` is present in `s.2` (`s.2 x = some y`), then
`measProb (fun s => E s.1) ψ_co ≤ measProb Good ψ_co + 2 * Nv / |Y|`. -/
theorem zhandry_recording_split_bound
    {Nv : ℕ} {φ_std : QState (StdState A X Y)} {ψ_co : QState (COState A X Y)}
    (hEq : decompAll ψ_co = embedStd φ_std) (hφ : IsUnitState φ_std)
    (tr : A → Fin Nv → Option (X × Y))
    (hCons : ∀ (a : A) (H : X → Y), φ_std (a, H) ≠ 0 →
      ∀ (k : Fin Nv) (p : X × Y), tr a k = some p → H p.1 = p.2)
    (E : A → Prop) [DecidablePred E]
    (Good : COState A X Y → Prop) [DecidablePred Good]
    (hGood : ∀ s, E s.1 → (∀ (k : Fin Nv) (p : X × Y), tr s.1 k = some p → s.2 p.1 = some p.2) →
      Good s) :
    measProb (fun s => E s.1) ψ_co ≤
      measProb Good ψ_co + 2 * (Nv : ℝ) / (Fintype.card Y : ℝ) := by
  let Err : COState A X Y → Prop :=
    fun s => E s.1 ∧ ∃ (k : Fin Nv) (p : X × Y), tr s.1 k = some p ∧ s.2 p.1 ≠ some p.2
  let instErr : DecidablePred Err := Classical.decPred Err
  have himp : ∀ s : COState A X Y, E s.1 → Good s ∨ Err s := by
    intro s hE
    rcases Classical.em (∀ (k : Fin Nv) (p : X × Y), tr s.1 k = some p → s.2 p.1 = some p.2) with
      hall | hnot
    · exact Or.inl (hGood s hE hall)
    · right
      push Not at hnot
      exact ⟨hE, hnot⟩
  have hsplit : measProb (fun s => E s.1) ψ_co ≤
      measProb Good ψ_co + @measProb _ _ Err instErr ψ_co :=
    @measProb_le_add_of_imp (COState A X Y) _ (fun s => E s.1) Good Err _ _ instErr himp ψ_co
  have hrec : @measProb _ _ Err instErr ψ_co ≤
      (2 * (Nv : ℝ) / (Fintype.card Y : ℝ)) * measProb (fun s => E s.1) φ_std :=
    @zhandry_recording_error_bound A X Y _ _ _ _ _ Nv φ_std ψ_co hEq tr hCons E _ instErr
  have hmeas_le_one : measProb (fun s : StdState A X Y => E s.1) φ_std ≤ 1 :=
    measProb_le_one (fun s : StdState A X Y => E s.1) hφ
  have hmul : (2 * (Nv : ℝ) / (Fintype.card Y : ℝ)) * measProb (fun s => E s.1) φ_std ≤
      2 * (Nv : ℝ) / (Fintype.card Y : ℝ) :=
    (mul_le_mul_of_nonneg_left hmeas_le_one
      (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _))).trans_eq
      (mul_one _)
  exact hsplit.trans (add_le_add le_rfl (hrec.trans hmul))

end RecordingLemma

/-! ## Part 5: Standard Permutation/XOR Oracle & Reversible Transcript-Recording Verifier

Constructs a concrete deterministic reversible classical-oracle verifier (`verUOfComp`,
`verFinalOfComp`) running any bounded-query `OracleComp (fun _ : X => Y) α` against the
standard permutation/XOR quantum oracle (`permOracleV` / `xorOracleV`), recording every
query-answer pair `(q_k, H q_k)` into a fresh, un-uncomputed transcript register `(trX, trY)`
while preserving the adversary's output register intact. Composing with Zhandry's recording
lemma (`zhandry_recording_error_bound`) yields `stdQro_classicalVerifier_recording_bound`,
eliminating any open `hAcc` assumption when lifting standard-QRO acceptance to compressed-oracle
database events.
-/

section ClassicalVerifier

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp

/-- Basis-permutation unitary `|s⟩ ↦ |π s⟩` induced by any equivalence `π : Equiv.Perm S`. -/
def permUnitary {S : Type*} (π : Equiv.Perm S) (ψ : QState S) : QState S :=
  fun s => ψ (π.symm s)

theorem isUnitary_permUnitary {S : Type*} [Fintype S] (π : Equiv.Perm S) :
    IsUnitary (permUnitary π) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  preserve_sqNorm ψ := by
    simp only [sqNorm, permUnitary]
    exact Equiv.sum_comp π.symm (fun s => ‖ψ s‖ ^ 2)

theorem permUnitary_comp {S : Type*} (π₁ π₂ : Equiv.Perm S) (ψ : QState S) :
    permUnitary π₂ (permUnitary π₁ ψ) = permUnitary (π₁.trans π₂) ψ := by
  funext s
  rfl

/-- Standard reversible oracle fiber unitary on `Y × W_rest`: maps `|y, w⟩ ↦ |opY u y, w⟩`
for any family of permutations `opY : Y → Equiv.Perm Y` (e.g., `Equiv.addRight` for an
`AddGroup Y` or bitwise XOR on fixed-width byte/bit vectors). -/
def permOracleV {X Y W_rest : Type*} (opY : Y → Equiv.Perm Y) :
    X → Y → QState (Y × W_rest) → QState (Y × W_rest) :=
  fun _ u ψ p => ψ ((opY u).symm p.1, p.2)

/-- Standard additive/XOR oracle fiber unitary `|y, w⟩ ↦ |y + u, w⟩` for any `AddGroup Y`. -/
def xorOracleV {X Y W_rest : Type*} [AddGroup Y] :
    X → Y → QState (Y × W_rest) → QState (Y × W_rest) :=
  permOracleV (fun u => Equiv.addRight u)

theorem isUnitary_permOracleV {X Y W_rest : Type*} [Fintype Y] [Fintype W_rest]
    (opY : Y → Equiv.Perm Y) (x : X) (u : Y) :
    IsUnitary (permOracleV (X := X) (W_rest := W_rest) opY x u) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  preserve_sqNorm ψ := by
    let π : Equiv.Perm (Y × W_rest) := (opY u).prodCongr (Equiv.refl W_rest)
    exact (isUnitary_permUnitary π).preserve_sqNorm ψ

theorem isUnitary_xorOracleV {X Y W_rest : Type*} [Fintype Y] [Fintype W_rest] [AddGroup Y]
    (x : X) (u : Y) :
    IsUnitary (xorOracleV (X := X) (Y := Y) (W_rest := W_rest) x u) :=
  isUnitary_permOracleV (fun u => Equiv.addRight u) x u

/-- Fresh classical verifier workspace register holding:
* saved adversary query/answer pair `(savedX, savedY)`,
* recorded query inputs `trX : Fin Nv → Option X`,
* recorded oracle answers `trY : Fin Nv → Y` (never uncomputed). -/
abbrev VerReg (X Y : Type*) (Nv : ℕ) :=
  (X × Y) × ((Fin Nv → Option X) × (Fin Nv → Y))

/-- Combined adversary + classical verifier basis state `X × (Y × (W_aux × VerReg X Y Nv))`.
Matches `X × W` with `W = Y × (W_aux × VerReg X Y Nv)` so `permOracleV opY` acts uniformly
for both adversary and verifier queries. -/
abbrev VerState (X Y W_aux : Type*) (Nv : ℕ) :=
  X × (Y × (W_aux × VerReg X Y Nv))

/-- Clean initial verifier workspace register. -/
def verRegInit {X Y : Type*} (x0 : X) (y0 : Y) (Nv : ℕ) : VerReg X Y Nv :=
  ((x0, y0), (fun _ => none, fun _ => y0))

/-- Saved adversary output register `(savedX, (savedY, w_aux))` inside `VerState`. -/
def verSavedAdv {X Y W_aux : Type*} {Nv : ℕ} (s : VerState X Y W_aux Nv) : X × (Y × W_aux) :=
  (s.2.2.2.1.1, (s.2.2.2.1.2, s.2.2.1))

/-- Recorded verifier query inputs `trX : Fin Nv → Option X`. -/
def verTrX {X Y W_aux : Type*} {Nv : ℕ} (s : VerState X Y W_aux Nv) : Fin Nv → Option X :=
  s.2.2.2.2.1

/-- Recorded verifier oracle answers `trY : Fin Nv → Y`. -/
def verTrY {X Y W_aux : Type*} {Nv : ℕ} (s : VerState X Y W_aux Nv) : Fin Nv → Y :=
  s.2.2.2.2.2

/-- Combined recorded transcript `Fin Nv → Option (X × Y)` extracted from `VerState`. -/
def verTranscript {X Y W_aux : Type*} {Nv : ℕ} (s : VerState X Y W_aux Nv) :
    Fin Nv → Option (X × Y) :=
  fun k => (verTrX s k).map fun x => (x, verTrY s k)

/-- Embed an adversary initial state `ψ0` on `X × (Y × W_aux)` into `VerState` by tensoring
with the clean basis state `|verRegInit x0 y0 Nv⟩`. -/
def liftAdvInit {X Y W_aux : Type*} [DecidableEq X] [DecidableEq Y]
    (x0 : X) (y0 : Y) (Nv : ℕ)
    (ψ0 : QState (X × (Y × W_aux))) : QState (VerState X Y W_aux Nv) :=
  fun s => if s.2.2.2 = verRegInit x0 y0 Nv then ψ0 (s.1, (s.2.1, s.2.2.1)) else 0

/-- Lift an adversary step unitary `U` on `X × (Y × W_aux)` to act trivially on `VerReg`. -/
def liftAdvStep {X Y W_aux : Type*} {Nv : ℕ}
    (U : QState (X × (Y × W_aux)) → QState (X × (Y × W_aux)))
    (ψ : QState (VerState X Y W_aux Nv)) : QState (VerState X Y W_aux Nv) :=
  fun s => U (fun a => ψ (a.1, (a.2.1, (a.2.2, s.2.2.2)))) (s.1, (s.2.1, s.2.2.1))

/-- Equivalence rearranging `VerState` as `(X × (Y × W_aux)) × VerReg X Y Nv`. -/
private def verStateSplitEquiv (X Y W_aux : Type*) (Nv : ℕ) :
    VerState X Y W_aux Nv ≃ (X × (Y × W_aux)) × VerReg X Y Nv where
  toFun s := ((s.1, (s.2.1, s.2.2.1)), s.2.2.2)
  invFun p := (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem isUnitState_liftAdvInit {X Y W_aux : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype W_aux]
    (x0 : X) (y0 : Y) (Nv : ℕ)
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0) :
    IsUnitState (liftAdvInit x0 y0 Nv ψ0) := by
  rw [IsUnitState, sqNorm, ← Equiv.sum_comp (verStateSplitEquiv X Y W_aux Nv).symm,
    Fintype.sum_prod_type_right]
  have hsingle : ∀ r : VerReg X Y Nv,
      (∑ a : X × (Y × W_aux), ‖liftAdvInit x0 y0 Nv ψ0 ((verStateSplitEquiv X Y W_aux Nv).symm (a, r))‖ ^ 2) =
        if r = verRegInit x0 y0 Nv then sqNorm ψ0 else 0 := by
    intro r
    by_cases hr : r = verRegInit x0 y0 Nv
    · subst hr; simp [liftAdvInit, verStateSplitEquiv, sqNorm]
    · simp [liftAdvInit, verStateSplitEquiv, hr]
  simp_rw [hsingle]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hψ0

theorem isUnitary_liftAdvStep {X Y W_aux : Type*} [Fintype X] [Fintype Y] [Fintype W_aux]
    {Nv : ℕ} {U : QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))} (hU : IsUnitary U) :
    IsUnitary (liftAdvStep (Nv := Nv) U) where
  map_add ψ φ := by
    funext ⟨x, y, w, r⟩
    change U ((fun a : X × (Y × W_aux) => ψ (a.1, (a.2.1, (a.2.2, r)))) +
        (fun a : X × (Y × W_aux) => φ (a.1, (a.2.1, (a.2.2, r)))))
      (x, (y, w)) = _
    rw [hU.map_add]; rfl
  map_smul c ψ := by
    funext ⟨x, y, w, r⟩
    change U (c • fun a : X × (Y × W_aux) => ψ (a.1, (a.2.1, (a.2.2, r)))) (x, (y, w)) = _
    rw [hU.map_smul]; rfl
  preserve_sqNorm ψ := by
    have hsplit : ∀ φ : QState (VerState X Y W_aux Nv),
        sqNorm φ = ∑ r : VerReg X Y Nv,
          sqNorm (fun a : X × (Y × W_aux) => φ (a.1, (a.2.1, (a.2.2, r)))) := fun φ => by
      rw [sqNorm, ← Equiv.sum_comp (verStateSplitEquiv X Y W_aux Nv).symm,
        Fintype.sum_prod_type_right]
      rfl
    rw [hsplit, hsplit]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact hU.preserve_sqNorm (fun a : X × (Y × W_aux) => ψ (a.1, (a.2.1, (a.2.2, r))))

/-- Running lifted adversary steps against `permOracleV opY` keeps the verifier register fixed
at `verRegInit x0 y0 Nv` and matches `runWithOracle H advU (permOracleV opY) ψ0 q` pointwise. -/
theorem runWithOracle_liftAdvStep {X Y W_aux : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype W_aux]
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (Nv : ℕ)
    (H : X → Y) {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k)) (ψ0 : QState (X × (Y × W_aux))) :
    ∀ (q : ℕ) (s : VerState X Y W_aux Nv),
      runWithOracle H (fun k => liftAdvStep (Nv := Nv) (advU k)) (permOracleV opY)
          (liftAdvInit x0 y0 Nv ψ0) q s =
        if s.2.2.2 = verRegInit x0 y0 Nv then
          runWithOracle H advU (permOracleV opY) ψ0 q (s.1, (s.2.1, s.2.2.1))
        else 0
  | 0, _ => rfl
  | q + 1, (x, (y, (w, r))) => by
      have hih := runWithOracle_liftAdvStep opY x0 y0 Nv H hAdvU ψ0 q
      by_cases hr : r = verRegInit x0 y0 Nv
      · subst hr
        have hslice : (fun a : X × (Y × W_aux) =>
            runWithOracle H (fun k => liftAdvStep (Nv := Nv) (advU k))
              (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) q
              (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 Nv)))) =
            runWithOracle H advU (permOracleV opY) ψ0 q := by
          funext a
          simpa using hih (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 Nv)))
        simp only [runWithOracle, permOracleV, liftAdvStep, ↓reduceIte, hslice]
      · have hzero : (fun a : X × (Y × W_aux) =>
            runWithOracle H (fun k => liftAdvStep (Nv := Nv) (advU k))
              (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) q (a.1, (a.2.1, (a.2.2, r)))) = 0 := by
          funext a
          simpa [hr] using hih (a.1, (a.2.1, (a.2.2, r)))
        simp only [runWithOracle, permOracleV, liftAdvStep, hr, ↓reduceIte, hzero,
          (hAdvU q).map_zero]
        rfl

/-! ### Classical Replay & Reversible Verifier Step Permutations -/

/-- Replay an oracle computation `c : OracleComp (fun _ : X => Y) α` for `k` steps starting at
answer index `idx`, feeding `ans idx, ..., ans (idx + k - 1)`. -/
def replayCompAt {X Y α : Type*} (ans : ℕ → Y) :
    ℕ → ℕ → OracleComp (fun _ : X => Y) α → OracleComp (fun _ : X => Y) α
  | _, 0, c => c
  | _, _ + 1, .pure a => .pure a
  | idx, k + 1, .queryBind _ qk => replayCompAt ans (idx + 1) k (qk (ans idx))

/-- `replayCompAt ans idx k c` depends only on `ans j` for `idx ≤ j < idx + k`. -/
theorem replayCompAt_congr {X Y α : Type*} {ans₁ ans₂ : ℕ → Y} :
    ∀ (idx k : ℕ) (c : OracleComp (fun _ : X => Y) α),
      (∀ j, idx ≤ j → j < idx + k → ans₁ j = ans₂ j) →
      replayCompAt ans₁ idx k c = replayCompAt ans₂ idx k c
  | _, 0, _, _ => rfl
  | _, _ + 1, .pure _, _ => rfl
  | idx, k + 1, .queryBind _ qk, h => by
      simp only [replayCompAt]
      rw [h idx le_rfl (by omega)]
      exact replayCompAt_congr (idx + 1) k (qk (ans₂ idx)) fun j hj1 hj2 =>
        h j (by omega) (by omega)

/-- Next query made by `c` at step `k` when prior queries `0 .. k - 1` received `ans 0 .. ans (k - 1)`,
or `none` if `c` already returned `pure _`. -/
def nextQueryAt {X Y α : Type*} (ans : ℕ → Y) (k : ℕ)
    (c : OracleComp (fun _ : X => Y) α) : Option X :=
  match replayCompAt ans 0 k c with
  | .pure _ => none
  | .queryBind x _ => some x

theorem nextQueryAt_congr {X Y α : Type*} {ans₁ ans₂ : ℕ → Y} (k : ℕ)
    (c : OracleComp (fun _ : X => Y) α)
    (h : ∀ j < k, ans₁ j = ans₂ j) :
    nextQueryAt ans₁ k c = nextQueryAt ans₂ k c := by
  unfold nextQueryAt
  rw [replayCompAt_congr 0 k c fun j _ hj => h j (by omega)]

/-- Extend a finite answer register `trY : Fin Nv → Y` to `ℕ → Y` with fallback `y0`. -/
def trYFun {Y : Type*} {Nv : ℕ} (y0 : Y) (trY : Fin Nv → Y) (i : ℕ) : Y :=
  if h : i < Nv then trY ⟨i, h⟩ else y0

private theorem exists_outcome_of_verTrace_aux {X Y α : Type*} [DecidableEq X] :
    ∀ {c : OracleComp (fun _ : X => Y) α} {idx m : ℕ},
      c.QueryBound m →
      ∀ (H : X → Y) (ans : ℕ → Y),
      (∀ j < m, ∀ x, (match replayCompAt ans idx j c with
          | .pure _ => none | .queryBind x' _ => some x') = some x → ans (idx + j) = H x) →
      ∀ (l₀ : Log (fun _ : X => Y)),
        (∀ x y, l₀.dlookup x = some y → H x = y) →
        ∃ l₁ : Log (fun _ : X => Y),
          Outcome c l₀ (c.run H) l₁ ∧
          (∀ x y, l₁.dlookup x = some y → H x = y) ∧
          (∀ x y, l₁.dlookup x = some y →
            l₀.dlookup x = some y ∨
            ∃ j < m, (match replayCompAt ans idx j c with
              | .pure _ => none | .queryBind x' _ => some x') = some x ∧ ans (idx + j) = y)
  | .pure a, _, _, _, _, _, _, l₀, hl₀ =>
      ⟨l₀, ⟨rfl, rfl⟩, hl₀, fun _ _ h => Or.inl h⟩
  | .queryBind x qk, _, 0, hb, _, _, _, _, _ => False.elim hb
  | .queryBind x qk, idx, m + 1, hb, H, ans, hStep, l₀, hl₀ => by
      have h0 : ans idx = H x := by
        simpa [replayCompAt] using hStep 0 (Nat.succ_pos m) x rfl
      have hStep' : ∀ j < m, ∀ x', (match replayCompAt ans (idx + 1) j (qk (H x)) with
          | .pure _ => none | .queryBind x'' _ => some x'') = some x' →
          ans ((idx + 1) + j) = H x' := by
        intro j hj x' hq
        have := hStep (j + 1) (Nat.succ_lt_succ hj) x' (by simpa [replayCompAt, h0] using hq)
        rwa [Nat.add_assoc, Nat.add_comm 1 j]
      cases hlu : l₀.dlookup x with
      | some y =>
        have hy : H x = y := hl₀ x y hlu
        subst hy
        obtain ⟨l₁, hout, hl₁, hrec⟩ :=
          exists_outcome_of_verTrace_aux (hb (H x)) H ans hStep' l₀ hl₀
        refine ⟨l₁, (outcome_queryBind_of_lookup hlu _ _ _).mpr hout, hl₁, fun x' y' h' => ?_⟩
        rcases hrec x' y' h' with h0' | ⟨j, hj, hqj, haj⟩
        · exact Or.inl h0'
        · right
          refine ⟨j + 1, Nat.succ_lt_succ hj, by simpa [replayCompAt, h0] using hqj, ?_⟩
          rwa [Nat.add_assoc, Nat.add_comm 1 j] at haj
      | none =>
        have hl₀' : ∀ x' y', (l₀ ++ ([⟨x, H x⟩] : Log (fun _ : X => Y))).dlookup x' = some y' →
            H x' = y' := by
          intro x' y' h'
          rw [List.dlookup_append] at h'
          cases h1 : l₀.dlookup x' with
          | some y1 =>
            rw [h1, Option.some_or, Option.some.injEq] at h'
            subst h'
            exact hl₀ x' y1 h1
          | none =>
            rw [h1, Option.none_or] at h'
            by_cases hxx' : x' = x
            · subst hxx'; simpa using h'
            · simp [List.dlookup] at h'
              exact absurd h'.1.symm hxx'
        obtain ⟨l₁, hout, hl₁, hrec⟩ :=
          exists_outcome_of_verTrace_aux (hb (H x)) H ans hStep' (l₀ ++ [⟨x, H x⟩]) hl₀'
        refine ⟨l₁, (outcome_queryBind_of_fresh hlu _ _ _).mpr ⟨H x, hout⟩, hl₁, fun x' y' h' => ?_⟩
        rcases hrec x' y' h' with h0' | ⟨j, hj, hqj, haj⟩
        · rw [List.dlookup_append] at h0'
          cases h1 : l₀.dlookup x' with
          | some y1 =>
            rw [h1, Option.some_or, Option.some.injEq] at h0'
            subst h0'
            exact Or.inl rfl
          | none =>
            rw [h1, Option.none_or] at h0'
            by_cases hxx' : x' = x
            · subst hxx'
              simp only [List.dlookup_cons_eq, Option.some.injEq] at h0'
              right
              exact ⟨0, Nat.succ_pos m, by simp [replayCompAt], by simpa [h0] using h0'⟩
            · simp [List.dlookup] at h0'
              exact absurd h0'.1.symm hxx'
        · right
          refine ⟨j + 1, Nat.succ_lt_succ hj, by simpa [replayCompAt, h0] using hqj, ?_⟩
          rwa [Nat.add_assoc, Nat.add_comm 1 j] at haj

/-- From a classical verifier trace recording every query-answer pair of `c` against `H`,
extract a canonical execution log `l_ver` with `Outcome c [] (c.run H) l_ver` whose every entry
appears in the trace `(nextQueryAt ans k c, ans k)`. -/
theorem exists_outcome_of_verTrace {X Y α : Type*} [DecidableEq X]
    {c : OracleComp (fun _ : X => Y) α} {Nv : ℕ} (hb : c.QueryBound Nv)
    (H : X → Y) (ans : ℕ → Y)
    (hStep : ∀ k < Nv, ∀ x, nextQueryAt ans k c = some x → ans k = H x) :
    ∃ l_ver : Log (fun _ : X => Y),
      Outcome c [] (c.run H) l_ver ∧
      (∀ x y, l_ver.dlookup x = some y → H x = y) ∧
      (∀ x y, l_ver.dlookup x = some y → ∃ k < Nv, nextQueryAt ans k c = some x ∧ ans k = y) := by
  obtain ⟨l₁, hout, hl₁, hrec⟩ :=
    exists_outcome_of_verTrace_aux hb H ans (idx := 0)
      (fun j hj x hx => by simpa using hStep j hj x hx) [] (fun _ _ h => by simp at h)
  refine ⟨l₁, hout, hl₁, fun x y hxy => ?_⟩
  rcases hrec x y hxy with hnil | ⟨j, hj, hqj, haj⟩
  · simp at hnil
  · exact ⟨j, hj, hqj, by simpa using haj⟩

/-- Swap `(x, y)` with `(savedX, savedY)` inside `VerState`. -/
def swapXYPerm {X Y W_aux : Type*} {Nv : ℕ} : Equiv.Perm (VerState X Y W_aux Nv) where
  toFun s := (s.2.2.2.1.1, (s.2.2.2.1.2, (s.2.2.1, ((s.1, s.2.1), s.2.2.2.2))))
  invFun s := (s.2.2.2.1.1, (s.2.2.2.1.2, (s.2.2.1, ((s.1, s.2.1), s.2.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Swap oracle answer register `y` with transcript slot `trY k`. -/
def swapTrYPerm {X Y W_aux : Type*} {Nv : ℕ} (k : Fin Nv) :
    Equiv.Perm (VerState X Y W_aux Nv) where
  toFun s :=
    (s.1, (s.2.2.2.2.2 k, (s.2.2.1, (s.2.2.2.1, (s.2.2.2.2.1, Function.update s.2.2.2.2.2 k s.2.1)))))
  invFun s :=
    (s.1, (s.2.2.2.2.2 k, (s.2.2.1, (s.2.2.2.1, (s.2.2.2.2.1, Function.update s.2.2.2.2.2 k s.2.1)))))
  left_inv s := by
    rcases s with ⟨x, y, w, sxy, trX, trY⟩
    simp [Function.update_self, Function.update_idem]
  right_inv s := by
    rcases s with ⟨x, y, w, sxy, trX, trY⟩
    simp [Function.update_self, Function.update_idem]

/-- Controlled involution on the query input register `x`: swaps `x0 ↔ target rest`, where
`target` depends only on registers outside `x`. -/
def ctrlSwapXPerm {X Y W_aux : Type*} [DecidableEq X] {Nv : ℕ} (x0 : X)
    (target : (Y × (W_aux × VerReg X Y Nv)) → X) : Equiv.Perm (VerState X Y W_aux Nv) where
  toFun s := (Equiv.swap x0 (target s.2) s.1, s.2)
  invFun s := (Equiv.swap x0 (target s.2) s.1, s.2)
  left_inv s := by
    rcases s with ⟨x, rest⟩
    simp [Equiv.swap_apply_self]
  right_inv s := by
    rcases s with ⟨x, rest⟩
    simp [Equiv.swap_apply_self]

/-- Controlled involution on transcript query slot `trX k`: swaps `none ↔ target`, where
`target` depends only on `(savedX, savedY), w_aux, trY` (independent of `trX`). -/
def ctrlSwapTrXPerm {X Y W_aux : Type*} [DecidableEq X] {Nv : ℕ} (k : Fin Nv)
    (target : (X × Y) → W_aux → (Fin Nv → Y) → Option X) :
    Equiv.Perm (VerState X Y W_aux Nv) where
  toFun s :=
    (s.1, (s.2.1, (s.2.2.1, (s.2.2.2.1,
      (Function.update s.2.2.2.2.1 k
        (Equiv.swap none (target s.2.2.2.1 s.2.2.1 s.2.2.2.2.2) (s.2.2.2.2.1 k)),
       s.2.2.2.2.2)))))
  invFun s :=
    (s.1, (s.2.1, (s.2.2.1, (s.2.2.2.1,
      (Function.update s.2.2.2.2.1 k
        (Equiv.swap none (target s.2.2.2.1 s.2.2.1 s.2.2.2.2.2) (s.2.2.2.2.1 k)),
       s.2.2.2.2.2)))))
  left_inv s := by
    rcases s with ⟨x, y, w, sxy, trX, trY⟩
    simp [Function.update_self, Function.update_idem]
  right_inv s := by
    rcases s with ⟨x, y, w, sxy, trX, trY⟩
    simp [Function.update_self, Function.update_idem]

/-- Basis permutation executed by the reversible classical verifier before oracle query `k`. -/
def verStepPerm {X Y W_aux α : Type*} [DecidableEq X]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (x0 : X) (y0 : Y) (Nv : ℕ) : ℕ → Equiv.Perm (VerState X Y W_aux Nv)
  | 0 =>
      if h0 : 0 < Nv then
        let k0 : Fin Nv := ⟨0, h0⟩
        (swapXYPerm.trans
          (ctrlSwapTrXPerm k0 fun sxy w trY =>
            nextQueryAt (trYFun y0 trY) 0 (comp (sxy.1, (sxy.2, w))))).trans
          (ctrlSwapXPerm x0 fun rest => (rest.2.2.2.1 k0).getD x0)
      else Equiv.refl _
  | k + 1 =>
      if hk : k + 1 < Nv then
        let kPrev : Fin Nv := ⟨k, Nat.lt_of_succ_lt hk⟩
        let kCur : Fin Nv := ⟨k + 1, hk⟩
        (((swapTrYPerm kPrev).trans
          (ctrlSwapXPerm x0 fun rest => (rest.2.2.2.1 kPrev).getD x0)).trans
          (ctrlSwapTrXPerm kCur fun sxy w trY =>
            nextQueryAt (trYFun y0 trY) (k + 1) (comp (sxy.1, (sxy.2, w))))).trans
          (ctrlSwapXPerm x0 fun rest => (rest.2.2.2.1 kCur).getD x0)
      else Equiv.refl _

/-- Final basis permutation executed by the reversible classical verifier after all `Nv` oracle
queries: moves the final oracle answer `y` into `trY (Nv - 1)` and uncomputes `x` (or swaps
`(x, y)` into `(savedX, savedY)` when `Nv = 0`). -/
def verFinalPerm {X Y W_aux : Type*} [DecidableEq X]
    (x0 : X) (Nv : ℕ) : Equiv.Perm (VerState X Y W_aux Nv) :=
  if hNv : 0 < Nv then
    let kLast : Fin Nv := ⟨Nv - 1, Nat.sub_lt hNv Nat.one_pos⟩
    (swapTrYPerm kLast).trans (ctrlSwapXPerm x0 fun rest => (rest.2.2.2.1 kLast).getD x0)
  else swapXYPerm

/-- Concrete reversible verifier query-step unitary `verUOfComp`. -/
def verUOfComp {X Y W_aux α : Type*} [DecidableEq X]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (x0 : X) (y0 : Y) (Nv : ℕ) (k : ℕ) :
    QState (VerState X Y W_aux Nv) → QState (VerState X Y W_aux Nv) :=
  permUnitary (verStepPerm comp x0 y0 Nv k)

/-- Concrete reversible verifier finalization unitary `verFinalOfComp`. -/
def verFinalOfComp {X Y W_aux : Type*} [DecidableEq X]
    (x0 : X) (Nv : ℕ) :
    QState (VerState X Y W_aux Nv) → QState (VerState X Y W_aux Nv) :=
  permUnitary (verFinalPerm x0 Nv)

theorem isUnitary_verUOfComp {X Y W_aux α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype W_aux]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (x0 : X) (y0 : Y) (Nv k : ℕ) :
    IsUnitary (verUOfComp comp x0 y0 Nv k) :=
  isUnitary_permUnitary _

theorem isUnitary_verFinalOfComp {X Y W_aux : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype W_aux] (x0 : X) (Nv : ℕ) :
    IsUnitary (verFinalOfComp (Y := Y) (W_aux := W_aux) x0 Nv) :=
  isUnitary_permUnitary _

/-- Standard classical-oracle permutation `|x, y, rest⟩ ↦ |x, opY (H x) y, rest⟩`. -/
def stdOraclePerm {X Y W_rest : Type*} (opY : Y → Equiv.Perm Y) (H : X → Y) :
    Equiv.Perm (X × (Y × W_rest)) where
  toFun s := (s.1, (opY (H s.1) s.2.1, s.2.2))
  invFun s := (s.1, ((opY (H s.1)).symm s.2.1, s.2.2))
  left_inv s := by rcases s with ⟨x, y, r⟩; simp
  right_inv s := by rcases s with ⟨x, y, r⟩; simp

/-- Composition of the first `m` verifier steps + oracle queries against fixed `H`. -/
def verPrefixPerm {X Y W_aux α : Type*} [DecidableEq X]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (Nv : ℕ) (H : X → Y) :
    ℕ → Equiv.Perm (VerState X Y W_aux Nv)
  | 0 => Equiv.refl _
  | m + 1 =>
      ((verPrefixPerm comp opY x0 y0 Nv H m).trans (verStepPerm comp x0 y0 Nv m)).trans
        (stdOraclePerm opY H)

/-- Full permutation of the `Nv`-query classical verifier + finalization against fixed `H`. -/
def verFullPerm {X Y W_aux α : Type*} [DecidableEq X]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (Nv : ℕ) (H : X → Y) :
    Equiv.Perm (VerState X Y W_aux Nv) :=
  (verPrefixPerm comp opY x0 y0 Nv H Nv).trans (verFinalPerm x0 Nv)

theorem runWithOracle_verUOfComp_eq_perm {X Y W_aux α : Type*} [DecidableEq X]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (Nv : ℕ) (H : X → Y)
    (ψ : QState (VerState X Y W_aux Nv)) :
    ∀ m : ℕ,
      runWithOracle H (verUOfComp comp x0 y0 Nv) (permOracleV opY) ψ m =
        permUnitary (verPrefixPerm comp opY x0 y0 Nv H m) ψ
  | 0 => rfl
  | m + 1 => by
      simp only [runWithOracle, verUOfComp, verPrefixPerm,
        runWithOracle_verUOfComp_eq_perm comp opY x0 y0 Nv H ψ m]
      funext ⟨x, y, rest⟩
      rfl

theorem verFinal_runWithOracle_verUOfComp_eq_perm {X Y W_aux α : Type*} [DecidableEq X]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (Nv : ℕ) (H : X → Y)
    (ψ : QState (VerState X Y W_aux Nv)) :
    verFinalOfComp x0 Nv (runWithOracle H (verUOfComp comp x0 y0 Nv) (permOracleV opY) ψ Nv) =
      permUnitary (verFullPerm comp opY x0 y0 Nv H) ψ := by
  rw [verFinalOfComp, runWithOracle_verUOfComp_eq_perm, permUnitary_comp]
  rfl

/-- Exact step-by-step state invariant of `verPrefixPerm` for `1 ≤ m ≤ Nv`. -/
private theorem verPrefixPerm_invariant {X Y W_aux α : Type*} [DecidableEq X]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    (Nv : ℕ) (H : X → Y) (a_adv : X × (Y × W_aux)) :
    ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ Nv),
      let s := verPrefixPerm comp opY x0 y0 Nv H m (a_adv.1, (a_adv.2.1, (a_adv.2.2, verRegInit x0 y0 Nv)))
      verSavedAdv s = a_adv ∧
      (∀ k : Fin Nv, k.val < m →
        verTrX s k = nextQueryAt (trYFun y0 (verTrY s)) k.val (comp a_adv)) ∧
      (∀ k : Fin Nv, m ≤ k.val → verTrX s k = none) ∧
      (∀ k : Fin Nv, k.val + 1 < m → verTrY s k = H ((verTrX s k).getD x0)) ∧
      (∀ k : Fin Nv, m ≤ k.val + 1 → verTrY s k = y0) ∧
      s.1 = (verTrX s ⟨m - 1, by omega⟩).getD x0 ∧
      s.2.1 = H s.1 := by
  intro m
  induction m with
  | zero => intro hm1; omega
  | succ m ih =>
    intro _ hm2
    cases m with
    | zero =>
      have h0 : 0 < Nv := hm2
      set q0 := nextQueryAt (trYFun y0 (fun _ : Fin Nv => y0)) 0 (comp a_adv)
      have hs_eq :
          verPrefixPerm comp opY x0 y0 Nv H 1
              (a_adv.1, (a_adv.2.1, (a_adv.2.2, verRegInit x0 y0 Nv))) =
            (q0.getD x0, (H (q0.getD x0), (a_adv.2.2,
              ((a_adv.1, a_adv.2.1),
                (Function.update (fun _ : Fin Nv => (none : Option X)) ⟨0, h0⟩ q0,
                 fun _ : Fin Nv => y0))))) := by
        simp [verPrefixPerm, verStepPerm, h0, swapXYPerm, ctrlSwapTrXPerm, ctrlSwapXPerm,
          stdOraclePerm, verRegInit, Equiv.swap_apply_left, hopY, q0]
      rw [hs_eq]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · intro k hk
        have hk0 : k = ⟨0, h0⟩ := Fin.ext (by dsimp; omega)
        subst hk0
        simp [verTrX, verTrY, q0]
      · intro k hk
        have hne : k ≠ ⟨0, h0⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [verTrX, Function.update_of_ne hne]
      · intro k hk; omega
      · intro _ _; rfl
      · simp [verTrX]
    | succ m' =>
      set m := m' + 1
      have hm1 : 1 ≤ m := Nat.succ_pos m'
      have hm_lt : m < Nv := hm2
      obtain ⟨hSaved, hTrX_lt, hTrX_ge, hTrY_lt, hTrY_ge, hx_prev, hy_prev⟩ :=
        ih hm1 (Nat.le_of_lt hm_lt)
      set sPrev := verPrefixPerm comp opY x0 y0 Nv H m
        (a_adv.1, (a_adv.2.1, (a_adv.2.2, verRegInit x0 y0 Nv)))
      let kPrev : Fin Nv := ⟨m', Nat.lt_of_succ_lt hm_lt⟩
      let kCur : Fin Nv := ⟨m, hm_lt⟩
      have hkPrev_eq : (⟨m - 1, by omega⟩ : Fin Nv) = kPrev := Fin.ext rfl
      rw [hkPrev_eq] at hx_prev
      have hTrY_kPrev : verTrY sPrev kPrev = y0 := hTrY_ge kPrev (by dsimp [kPrev, m]; omega)
      have hTrX_kCur : verTrX sPrev kCur = none := hTrX_ge kCur (by dsimp [kCur]; omega)
      set trY_new : Fin Nv → Y := Function.update (verTrY sPrev) kPrev sPrev.2.1
      set qCur : Option X := nextQueryAt (trYFun y0 trY_new) m (comp a_adv)
      set trX_new : Fin Nv → Option X := Function.update (verTrX sPrev) kCur qCur
      have hs_eq :
          verPrefixPerm comp opY x0 y0 Nv H (m + 1)
              (a_adv.1, (a_adv.2.1, (a_adv.2.2, verRegInit x0 y0 Nv))) =
            (qCur.getD x0, (H (qCur.getD x0), (a_adv.2.2,
              ((a_adv.1, a_adv.2.1), (trX_new, trY_new))))) := by
        have hstep :
            verStepPerm comp x0 y0 Nv m sPrev =
              (qCur.getD x0, (y0, (a_adv.2.2, ((a_adv.1, a_adv.2.1), (trX_new, trY_new))))) := by
          rcases sPrev_eq : sPrev with ⟨xP, yP, wP, ⟨sxP, syP⟩, trXP, trYP⟩
          have hSaved' : (sxP, (syP, wP)) = a_adv := by simpa [verSavedAdv, sPrev_eq] using hSaved
          have hxP : xP = (trXP kPrev).getD x0 := by simpa [verTrX, sPrev_eq] using hx_prev
          have htrYP : trYP kPrev = y0 := by simpa [verTrY, sPrev_eq] using hTrY_kPrev
          have htrXP : trXP kCur = none := by simpa [verTrX, sPrev_eq] using hTrX_kCur
          have hwP : wP = a_adv.2.2 := congrArg (fun p : X × (Y × W_aux) => p.2.2) hSaved'
          have hsxP : sxP = a_adv.1 := congrArg Prod.fst hSaved'
          have hsyP : syP = a_adv.2.1 := congrArg (fun p : X × (Y × W_aux) => p.2.1) hSaved'
          have htrY_new_eq : trY_new = Function.update trYP kPrev yP := by
            simp [trY_new, verTrY, sPrev_eq]
          have htrX_new_eq : trX_new = Function.update trXP kCur qCur := by
            simp [trX_new, verTrX, sPrev_eq]
          have hqCur_eq : nextQueryAt (trYFun y0 (Function.update trYP kPrev yP)) m
              (comp (sxP, (syP, wP))) = qCur := by
            rw [← htrY_new_eq, hSaved']
          have hhm : m' + 1 < Nv := hm_lt
          change verStepPerm comp x0 y0 Nv (m' + 1) (xP, (yP, (wP, ((sxP, syP), (trXP, trYP))))) = _
          simp only [verStepPerm, hhm, ↓reduceDIte, Equiv.trans_apply, swapTrYPerm,
            ctrlSwapXPerm, ctrlSwapTrXPerm, Equiv.coe_fn_mk]
          change (Equiv.swap x0
              ((Function.update trXP kCur
                (Equiv.swap none (nextQueryAt (trYFun y0 (Function.update trYP kPrev yP)) m
                  (comp (sxP, (syP, wP)))) (trXP kCur)) kCur).getD x0)
              (Equiv.swap x0 ((trXP kPrev).getD x0) xP),
            (trYP kPrev, (wP, ((sxP, syP),
              (Function.update trXP kCur
                (Equiv.swap none (nextQueryAt (trYFun y0 (Function.update trYP kPrev yP)) m
                  (comp (sxP, (syP, wP)))) (trXP kCur)),
               Function.update trYP kPrev yP))))) = _
          rw [hxP, Equiv.swap_apply_right, htrYP, htrXP, Equiv.swap_apply_left, hqCur_eq,
            Function.update_self, Equiv.swap_apply_left, ← htrY_new_eq, ← htrX_new_eq,
            hwP, hsxP, hsyP]
        change stdOraclePerm opY H (verStepPerm comp x0 y0 Nv m sPrev) = _
        rw [hstep]
        simp [stdOraclePerm, hopY]
      rw [hs_eq]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · intro k hk
        by_cases hkm : k.val = m
        · have hk_eq : k = kCur := Fin.ext hkm
          rw [hk_eq]
          change trX_new kCur = nextQueryAt (trYFun y0 trY_new) kCur.val (comp a_adv)
          simp [trX_new, qCur, kCur]
        · have hk_lt : k.val < m := by omega
          have hk_ne : k ≠ kCur := fun h => hkm (congrArg Fin.val h)
          change trX_new k = nextQueryAt (trYFun y0 trY_new) k.val (comp a_adv)
          rw [show trX_new k = verTrX sPrev k from Function.update_of_ne hk_ne _ _]
          rw [hTrX_lt k hk_lt]
          refine nextQueryAt_congr k.val (comp a_adv) fun j hj => ?_
          have hj_lt : j < Nv := by omega
          have hj_ne : (⟨j, hj_lt⟩ : Fin Nv) ≠ kPrev := by
            intro h
            have := congrArg Fin.val h
            dsimp [kPrev] at this
            omega
          simp [trYFun, hj_lt, trY_new, Function.update_of_ne hj_ne]
      · intro k hk
        have hk_ne : k ≠ kCur := fun h => by have := congrArg Fin.val h; dsimp [kCur] at this; omega
        change trX_new k = none
        rw [show trX_new k = verTrX sPrev k from Function.update_of_ne hk_ne _ _]
        exact hTrX_ge k (by omega)
      · intro k hk
        by_cases hk_last : k.val = m'
        · have hk_eq : k = kPrev := Fin.ext hk_last
          rw [hk_eq]
          have hne_pk : kPrev ≠ kCur := by
            intro h; have := congrArg Fin.val h; dsimp [kPrev, kCur, m] at this; omega
          change trY_new kPrev = H ((trX_new kPrev).getD x0)
          rw [show trY_new kPrev = sPrev.2.1 from Function.update_self kPrev _ _,
            show trX_new kPrev = verTrX sPrev kPrev from Function.update_of_ne hne_pk _ _,
            hy_prev, hx_prev]
        · have hk_lt : k.val + 1 < m := by dsimp [m]; omega
          have hk_ne_prev : k ≠ kPrev := fun h => hk_last (congrArg Fin.val h)
          have hk_ne_cur : k ≠ kCur := fun h => by
            have := congrArg Fin.val h; dsimp [kCur] at this; omega
          change trY_new k = H ((trX_new k).getD x0)
          rw [show trY_new k = verTrY sPrev k from Function.update_of_ne hk_ne_prev _ _,
            show trX_new k = verTrX sPrev k from Function.update_of_ne hk_ne_cur _ _]
          exact hTrY_lt k hk_lt
      · intro k hk
        have hk_ne_prev : k ≠ kPrev := fun h => by
          have := congrArg Fin.val h; dsimp [kPrev, m] at this; omega
        change trY_new k = y0
        rw [show trY_new k = verTrY sPrev k from Function.update_of_ne hk_ne_prev _ _]
        exact hTrY_ge k (by omega)
      · change qCur.getD x0 = (trX_new ⟨m + 1 - 1, _⟩).getD x0
        have hk_eq : (⟨m + 1 - 1, by omega⟩ : Fin Nv) = kCur := Fin.ext rfl
        rw [hk_eq, show trX_new kCur = qCur from Function.update_self kCur _ _]

/-- **Exact specification of the concrete `Nv`-query reversible classical verifier (`verFullPerm_spec`)**:
for every fixed classical oracle `H : X → Y` and every adversary basis state `a_adv`, running
`verFullPerm` from `(a_adv, verRegInit x0 y0 Nv)` produces a state `s_fin` that:
1. preserves the adversary output intact (`verSavedAdv s_fin = a_adv`),
2. records every query `nextQueryAt` of `comp a_adv` in `verTrX s_fin`, and
3. records the exact oracle answer `H x` in `verTrY s_fin` for every slot `k : Fin Nv`. -/
theorem verFullPerm_spec {X Y W_aux α : Type*} [DecidableEq X]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    (Nv : ℕ) (H : X → Y) (a_adv : X × (Y × W_aux)) :
    let s := verFullPerm comp opY x0 y0 Nv H (a_adv.1, (a_adv.2.1, (a_adv.2.2, verRegInit x0 y0 Nv)))
    verSavedAdv s = a_adv ∧
    (∀ k : Fin Nv, verTrX s k = nextQueryAt (trYFun y0 (verTrY s)) k.val (comp a_adv)) ∧
    (∀ k : Fin Nv, verTrY s k = H ((verTrX s k).getD x0)) := by
  by_cases hNv : 0 < Nv
  · obtain ⟨hSaved, hTrX_lt, _, hTrY_lt, _, hx_last, hy_last⟩ :=
      verPrefixPerm_invariant comp opY x0 y0 hopY Nv H a_adv Nv hNv le_rfl
    set sPrev := verPrefixPerm comp opY x0 y0 Nv H Nv
      (a_adv.1, (a_adv.2.1, (a_adv.2.2, verRegInit x0 y0 Nv)))
    let kLast : Fin Nv := ⟨Nv - 1, Nat.sub_lt hNv Nat.one_pos⟩
    have hs_fin :
        verFullPerm comp opY x0 y0 Nv H (a_adv.1, (a_adv.2.1, (a_adv.2.2, verRegInit x0 y0 Nv))) =
          (x0, (verTrY sPrev kLast, (sPrev.2.2.1,
            (sPrev.2.2.2.1, (verTrX sPrev, Function.update (verTrY sPrev) kLast sPrev.2.1))))) := by
      change verFinalPerm x0 Nv sPrev = _
      rcases sPrev_eq : sPrev with ⟨xP, yP, wP, sxyP, trXP, trYP⟩
      have hxP : xP = (trXP kLast).getD x0 := by simpa [verTrX, sPrev_eq] using hx_last
      simp only [verFinalPerm, hNv, ↓reduceDIte, Equiv.trans_apply, swapTrYPerm, ctrlSwapXPerm,
        Equiv.coe_fn_mk]
      change (Equiv.swap x0 ((trXP kLast).getD x0) xP,
          (trYP kLast, (wP, (sxyP, (trXP, Function.update trYP kLast yP))))) = _
      rw [hxP, Equiv.swap_apply_right]
      rfl
    rw [hs_fin]
    refine ⟨hSaved, ?_, ?_⟩
    · intro k
      change verTrX sPrev k = nextQueryAt (trYFun y0 (Function.update (verTrY sPrev) kLast sPrev.2.1)) k.val (comp a_adv)
      rw [hTrX_lt k k.isLt]
      refine nextQueryAt_congr k.val (comp a_adv) fun j hj => ?_
      have hj_lt : j < Nv := lt_trans hj k.isLt
      have hj_ne : (⟨j, hj_lt⟩ : Fin Nv) ≠ kLast := by
        intro h
        have := congrArg Fin.val h
        dsimp [kLast] at this
        have := k.isLt
        omega
      simp [trYFun, hj_lt, Function.update_of_ne hj_ne]
    · intro k
      change Function.update (verTrY sPrev) kLast sPrev.2.1 k = H ((verTrX sPrev k).getD x0)
      by_cases hkl : k = kLast
      · subst hkl
        rw [Function.update_self, hy_last, hx_last]
      · have hk_lt : k.val + 1 < Nv := by
          have hval : k.val ≠ Nv - 1 := fun h => hkl (Fin.ext h)
          have := k.isLt
          omega
        rw [Function.update_of_ne hkl]
        exact hTrY_lt k hk_lt
  · have h0 : Nv = 0 := by omega
    subst h0
    simp only [verFullPerm, verPrefixPerm, verFinalPerm, lt_self_iff_false, ↓reduceDIte,
      Equiv.refl_trans, swapXYPerm, Equiv.coe_fn_mk, verRegInit, verSavedAdv]
    exact ⟨trivial, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩

private theorem stdQro_classicalVerifier_pointwise
    {X Y W_aux α : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype W_aux]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    (ψ0 : QState (X × (Y × W_aux)))
    (Q Nv : ℕ) (H : X → Y)
    (P_std : (X × (Y × W_aux)) → Prop) [DecidablePred P_std]
    (E : VerState X Y W_aux Nv → Prop) [DecidablePred E]
    (hPE : ∀ a, P_std a →
      E (verFullPerm comp opY x0 y0 Nv H (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 Nv))))) :
    measProb P_std (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      measProb E (verFinalOfComp x0 Nv
        (runWithOracle H (verUOfComp comp x0 y0 Nv) (permOracleV opY)
          (runWithOracle H (fun k => liftAdvStep (Nv := Nv) (advU k))
            (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) Q) Nv)) := by
  classical
  rw [verFinal_runWithOracle_verUOfComp_eq_perm]
  let π := verFullPerm comp opY x0 y0 Nv H
  let embA : (X × (Y × W_aux)) → VerState X Y W_aux Nv :=
    fun a => π (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 Nv)))
  have hembA_inj : Function.Injective embA := by
    intro a₁ a₂ h
    have h' := π.injective h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2.1)
  have hamp : ∀ a : X × (Y × W_aux),
      permUnitary π (runWithOracle H (fun k => liftAdvStep (Nv := Nv) (advU k))
        (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) Q) (embA a) =
        runWithOracle H advU (permOracleV opY) ψ0 Q a := by
    intro a
    simp only [permUnitary, embA, Equiv.symm_apply_apply]
    have := runWithOracle_liftAdvStep opY x0 y0 Nv H hAdvU ψ0 Q
      (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 Nv)))
    simpa using this
  rw [measProb, sqNorm, measProb, sqNorm]
  calc ∑ a : X × (Y × W_aux),
          ‖proj P_std (runWithOracle H advU (permOracleV opY) ψ0 Q) a‖ ^ 2
      ≤ ∑ a : X × (Y × W_aux),
          ‖proj E (permUnitary π (runWithOracle H (fun k => liftAdvStep (Nv := Nv) (advU k))
            (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) Q)) (embA a)‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases hP : P_std a
        · have hEa : E (embA a) := hPE a hP
          simp [proj, hP, hEa, hamp a]
        · simp only [proj, hP, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
          exact sq_nonneg _
    _ = ∑ s ∈ Finset.univ.image embA,
          ‖proj E (permUnitary π (runWithOracle H (fun k => liftAdvStep (Nv := Nv) (advU k))
            (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) Q)) s‖ ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => hembA_inj h)]
    _ ≤ ∑ s : VerState X Y W_aux Nv,
          ‖proj E (permUnitary π (runWithOracle H (fun k => liftAdvStep (Nv := Nv) (advU k))
            (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) Q)) s‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

private theorem stdQro_classicalVerifier_transcript_cons
    {X Y W_aux α : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype W_aux]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    (ψ0 : QState (X × (Y × W_aux)))
    (Q Nv : ℕ)
    (s : VerState X Y W_aux Nv) (H : X → Y)
    (hne : liftAdvStd (verFinalOfComp x0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k)) (verUOfComp comp x0 y0 Nv))
        (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) (Q + Nv)) (s, H) ≠ 0) :
    ∀ (k : Fin Nv) (p : X × Y), verTranscript s k = some p → H p.1 = p.2 := by
  intro k p hp
  have hAdvExt : ∀ j, IsUnitary (liftAdvStep (Nv := Nv) (advU j)) := fun j =>
    isUnitary_liftAdvStep (hAdvU j)
  have hVerU : ∀ j, IsUnitary (verUOfComp comp x0 y0 Nv j) := isUnitary_verUOfComp comp x0 y0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := Y) (W_aux := W_aux) x0 Nv) :=
    isUnitary_verFinalOfComp x0 Nv
  set M : ℝ := (Fintype.card (X → Y) : ℝ)
  have hpt : liftAdvStd (verFinalOfComp x0 Nv)
      (stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j)) (verUOfComp comp x0 y0 Nv))
        (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) (Q + Nv)) (s, H) =
      verFinalOfComp x0 Nv (runWithOracle H (verUOfComp comp x0 y0 Nv) (permOracleV opY)
        (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV opY)
          (liftAdvInit x0 y0 Nv ψ0) Q) Nv) s /
        ((Real.sqrt M : ℝ) : ℂ) := by
    set c : ℂ := ((Real.sqrt M : ℝ) : ℂ)⁻¹
    have hfn : (fun a' =>
        stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j)) (verUOfComp comp x0 y0 Nv))
          (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) (Q + Nv) (a', H)) =
        c • runWithOracle H (verUOfComp comp x0 y0 Nv) (permOracleV opY)
          (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV opY)
            (liftAdvInit x0 y0 Nv ψ0) Q) Nv := by
      funext a'
      rw [stdRun_apply (isUnitary_combinedSteps Q hAdvExt hVerU) (isUnitary_permOracleV opY)
        (liftAdvInit x0 y0 Nv ψ0) (Q + Nv) a' H,
        runWithOracle_combinedSteps H Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp x0 y0 Nv) (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) Nv,
        div_eq_inv_mul]
      rfl
    change verFinalOfComp x0 Nv (fun a' =>
      stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j)) (verUOfComp comp x0 y0 Nv))
        (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) (Q + Nv) (a', H)) s = _
    rw [hfn, hVerFin.map_smul, div_eq_inv_mul]
    rfl
  have hne' : verFinalOfComp x0 Nv (runWithOracle H (verUOfComp comp x0 y0 Nv) (permOracleV opY)
      (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV opY)
        (liftAdvInit x0 y0 Nv ψ0) Q) Nv) s ≠ 0 := by
    intro hz
    apply hne
    rw [hpt, hz, zero_div]
  rw [verFinal_runWithOracle_verUOfComp_eq_perm] at hne'
  let π := verFullPerm comp opY x0 y0 Nv H
  let pre := π.symm s
  have hpre_reg : pre.2.2.2 = verRegInit x0 y0 Nv := by
    by_contra hnot
    apply hne'
    change runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV opY)
      (liftAdvInit x0 y0 Nv ψ0) Q pre = 0
    rw [runWithOracle_liftAdvStep opY x0 y0 Nv H hAdvU ψ0 Q pre]
    simp [hnot]
  have hs_eq : s = π (pre.1, (pre.2.1, (pre.2.2.1, verRegInit x0 y0 Nv))) := by
    have hpre_eq : pre = (pre.1, (pre.2.1, (pre.2.2.1, verRegInit x0 y0 Nv))) := by
      rcases pre with ⟨xP, yP, wP, rP⟩
      dsimp only at hpre_reg
      rw [hpre_reg]
    rw [← hpre_eq]
    exact (π.apply_symm_apply s).symm
  have hspec := (verFullPerm_spec comp opY x0 y0 hopY Nv H (pre.1, (pre.2.1, pre.2.2.1))).2.2 k
  rw [← hs_eq] at hspec
  unfold verTranscript at hp
  cases htk : verTrX s k with
  | none => simp [htk] at hp
  | some x =>
    simp only [htk, Option.map_some, Option.some.injEq] at hp
    subst hp
    rw [htk, Option.getD_some] at hspec
    exact hspec.symm

/-- Combined compressed-oracle `QQueryAlgorithm` running adversary `advU` (`Q` queries) followed
by the concrete reversible classical verifier `verUOfComp comp` (`Nv` queries) against
`permOracleV opY`. -/
noncomputable def verCOAlg
    {X Y W_aux α : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype W_aux]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ) :
    QQueryAlgorithm (VerState X Y W_aux Nv) X Y :=
  mkCOAlg (isUnitary_permOracleV opY)
    (isUnitary_combinedSteps Q (fun k => isUnitary_liftAdvStep (Nv := Nv) (hAdvU k))
      (isUnitary_verUOfComp comp x0 y0 Nv))
    (isUnitState_liftAdvInit x0 y0 Nv hψ0)

/-- **Standard-QRO to Compressed-Oracle Recording Reduction (`stdQro_classicalVerifier_recording_bound`)**:
running ANY `Q`-query quantum adversary `advU` against a uniform classical random oracle `H : X → Y`
(via `permOracleV opY`) has standard-QRO probability of any event `P_std a H` bounded by:
1. the compressed-oracle probability after running `advU` (`Q` queries) followed by the concrete
   reversible classical verifier `verUOfComp comp` (`Nv` queries) and `verFinalOfComp` that `E s.1`
   holds AND **every** recorded verifier query `(x, y)` is present in the compressed database
   `s.2` (`s.2 x = some y`), PLUS
2. the Zhandry recording error `2 * Nv / |Y|`.

Zero assumed `hAcc`: the recording invariant `∀ k x, verTrX s.1 k = some x → s.2 x = some (verTrY s.1 k)`
is proved unconditionally from `verFullPerm_spec` and `zhandry_recording_error_bound`. -/
theorem stdQro_classicalVerifier_recording_bound
    {X Y W_aux α : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype W_aux]
    (comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (P_std : (X × (Y × W_aux)) → (X → Y) → Prop)
    [∀ H, DecidablePred (fun a => P_std a H)]
    (E : VerState X Y W_aux Nv → Prop) [DecidablePred E]
    (hPE : ∀ a H, P_std a H →
      E (verFullPerm comp opY x0 y0 Nv H (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 Nv))))) :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y, measProb (fun a => P_std a H)
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      measProb (fun s : COState (VerState X Y W_aux Nv) X Y =>
          E s.1 ∧ ∀ (k : Fin Nv) (x : X), verTrX s.1 k = some x → s.2 x = some (verTrY s.1 k))
        (liftAdv (verFinalOfComp x0 Nv)
          (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv))) +
      2 * (Nv : ℝ) / (Fintype.card Y : ℝ) := by
  have hAdvExt : ∀ k, IsUnitary (liftAdvStep (Nv := Nv) (advU k)) :=
    fun k => isUnitary_liftAdvStep (hAdvU k)
  have hVerU : ∀ k, IsUnitary (verUOfComp comp x0 y0 Nv k) := isUnitary_verUOfComp comp x0 y0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := Y) (W_aux := W_aux) x0 Nv) :=
    isUnitary_verFinalOfComp x0 Nv
  have hψ0Ext : IsUnitState (liftAdvInit x0 y0 Nv ψ0) := isUnitState_liftAdvInit x0 y0 Nv hψ0
  set ψ_co : QState (COState (VerState X Y W_aux Nv) X Y) :=
    liftAdv (verFinalOfComp x0 Nv) (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv))
  set φ_std : QState (StdState (VerState X Y W_aux Nv) X Y) :=
    liftAdvStd (verFinalOfComp x0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k)) (verUOfComp comp x0 y0 Nv))
        (permOracleV opY) (liftAdvInit x0 y0 Nv ψ0) (Q + Nv))
  have havg :
      (1 / (Fintype.card (X → Y) : ℝ)) *
        ∑ H : X → Y, measProb (fun a => P_std a H)
          (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
        measProb (fun s => E s.1) ψ_co := by
    have heq := stdQro_verifier_final_eq_compressedOracle (isUnitary_permOracleV opY)
      hAdvExt hVerU hVerFin hψ0Ext Q Nv E
    dsimp only [ψ_co, verCOAlg]
    rw [← heq]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun H _ =>
        stdQro_classicalVerifier_pointwise comp opY x0 y0 hAdvU ψ0 Q Nv H
          (fun a => P_std a H) E (fun a hP => hPE a H hP))
      (by positivity)
  have hdecomp : decompAll ψ_co = embedStd φ_std := by
    dsimp only [ψ_co, φ_std, verCOAlg]
    rw [decompAll_liftAdv hVerFin,
      decompAll_runAlg_eq_embedStd (isUnitary_permOracleV opY) _ (fun _ => rfl)
        (liftAdvInit x0 y0 Nv ψ0) rfl (Q + Nv),
      liftAdv_embedStd hVerFin]
    rfl
  have hφ_unit : IsUnitState φ_std :=
    (isUnitary_liftAdvStd hVerFin).preserve_unit
      (isUnitState_stdRun (isUnitary_combinedSteps Q hAdvExt hVerU)
        (isUnitary_permOracleV opY) hψ0Ext (Q + Nv))
  have hCons : ∀ (s : VerState X Y W_aux Nv) (H : X → Y), φ_std (s, H) ≠ 0 →
      ∀ (k : Fin Nv) (p : X × Y), verTranscript s k = some p → H p.1 = p.2 :=
    fun s H hne => stdQro_classicalVerifier_transcript_cons comp opY x0 y0 hopY hAdvU ψ0 Q Nv s H hne
  have hrec_split := zhandry_recording_split_bound hdecomp hφ_unit verTranscript hCons E
    (fun s : COState (VerState X Y W_aux Nv) X Y =>
      E s.1 ∧ ∀ (k : Fin Nv) (x : X), verTrX s.1 k = some x → s.2 x = some (verTrY s.1 k))
    (fun s hE hall => ⟨hE, fun k x htx => hall k (x, verTrY s.1 k) (by simp [verTranscript, htx])⟩)
  exact havg.trans hrec_split

end ClassicalVerifier

end Cryptix.CertiFRI.Qrom
