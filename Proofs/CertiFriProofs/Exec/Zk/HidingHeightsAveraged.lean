import CertiFriProofs.Exec.Zk.HidingHvzkHeightsFri
import CertiFriProofs.P3.GoldilocksExt3ConjPow

/-!
# Zero knowledge for several heights, averaged over the out-of-domain and folding challenges

`hiding_hvzk_heights_fri` is exact zero knowledge for fixed challenges satisfying `HGood`, the
conjugate conditions `hβ`, `hinj`, `hdisj` and the query/degree conditions. Here `ζ` and the
first folding challenge `β₀` are uniform and independent on `K`, `[K : F] = 3`, the first
arity is `2 ^ j`, and the remaining challenge data are arbitrary functions of `(ζ, β₀)`:

* `ζ ∉ F` fails with probability `|F| / |K| = 1 / q²`;
* for `ζ ∉ F`: `ζ ^ N ≠ 1` and `Den(ζ) ≠ 0` hold when `X ^ N - 1` and `Den` split over `F`,
  `hinj` and `hdisj` hold by `injOn_pow_two_pow_conjQuot`, `pow_two_pow_conjQuot_not_mem`
  (the layer-1 positions being base-field points);
* `β₀` is a root of `conjQuot F ζ` with probability at most `2 / q³`;
* the remaining conditions (`FriRest`: base points, mask counts, batching span, query
  structure, degree budgets) fail with probability at most `εrest`, a parameter (`0` when they
  hold for every challenge, as for the deterministic query structure).

On the good challenges a `[0,1]`-valued test has the same expectation on the honest view and
on the simulator's view, whose input is the challenges only; elsewhere the two expectations
differ by at most `1`. Hence (`hiding_hvzk_heights_fri_avg`) the average over `(ζ, β₀)` of the
distinguishing advantage of any `[0,1]`-valued test is at most `1 / q² + 2 / q³ + εrest`;
`hiding_hvzk_heights_fri_avg_fp3` is the case `Fp3Model / GoldilocksField`, `q = p`.
-/

namespace CertiFri.Zk.HidingHeights

open CertiFri.Zk CertiFri.P3 Polynomial Module

/-! ## Expectations of equal laws -/

section Expect

/-- `unifExpect F g` as a sum over any finite set containing the range of `F`. -/
theorem unifExpect_eq_sum_of_mapsTo {Ω α : Type*} [Fintype Ω] [DecidableEq α] (F : Ω → α)
    (g : α → ℝ) (T : Finset α) (hT : ∀ ω, F ω ∈ T) :
    unifExpect F g = ∑ y ∈ T, g y * unifMass F y := by
  classical
  unfold unifExpect unifMass
  simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (F ω)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (hT ω) h

/-- Two pushforwards with the same mass function have the same expectations, for any (not
necessarily finite) value type. -/
theorem unifExpect_eq_of_unifMass_eq' {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {F₁ : Ω₁ → α} {F₂ : Ω₂ → α} (h : ∀ y, unifMass F₁ y = unifMass F₂ y) (g : α → ℝ) :
    unifExpect F₁ g = unifExpect F₂ g := by
  classical
  set T := Finset.univ.image F₁ ∪ Finset.univ.image F₂
  rw [unifExpect_eq_sum_of_mapsTo F₁ g T
      (fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω))),
    unifExpect_eq_sum_of_mapsTo F₂ g T
      (fun ω => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω)))]
  exact Finset.sum_congr rfl fun y _ => by rw [h y]

theorem unifExpect_nonneg_le_one {Ω α : Type*} [Fintype Ω] (F : Ω → α) {g : α → ℝ}
    (h0 : ∀ y, 0 ≤ g y) (h1 : ∀ y, g y ≤ 1) :
    0 ≤ unifExpect F g ∧ unifExpect F g ≤ 1 := by
  unfold unifExpect
  refine ⟨div_nonneg (Finset.sum_nonneg fun ω _ => h0 _) (Nat.cast_nonneg _), ?_⟩
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc ∑ ω, g (F ω) ≤ ∑ _ω : Ω, (1 : ℝ) := Finset.sum_le_sum fun ω _ => h1 _
    _ = Fintype.card Ω := by simp

end Expect

variable {F K : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [Fintype F] [Fintype K]
variable {d n w S P R WR : ℕ}

/-- The challenge conditions of `hiding_hvzk_heights_fri` other than those implied by `ζ ∉ F`
and `β₀` not a root of `conjQuot F ζ`: the `HGood` conditions on the base points, the masks
and the batching, and the query and degree conditions of the folding schedule, with the
layer-1 positions in the base field. -/
structure FriRest (C : HCircuit F K d n w S P R) (ch : HChal C WR) (rs : List (ℕ × K))
    (Q : ℕ → Set K) (Pq : ℕ → Finset K) (s : Fin R → K) : Prop where
  xs_inj : ∀ h, Function.Injective (ch.xs h)
  xs_N : ∀ h ℓ, ch.xs h ℓ ^ C.N h ≠ 1
  den_x : ∀ c ℓ, (C.Den c).eval (ch.xs (C.lay c) ℓ) ≠ 0
  span : Submodule.span F (Set.range ch.cR) = ⊤
  count : ∀ h, 2 * finrank F K + (ptSetL ch h).card ≤ C.N h
  one_nmem : (1 : F) ∉ MPts ch
  mask_count : finrank F K + (MPts ch).card + 1 ≤ 2 * C.N C.lm
  len : rs.length = R
  pos : ∀ p ∈ rs, 0 < p.1
  QP : ∀ j i, j < i → i ≤ R → ∀ y ∈ Q j, y ^ mrSeg rs j i ∈ Pq i
  xQ : ∀ k, algebraMap F K (ch.xs 0 k) ∈ Q 0
  base : ∀ y ∈ Pq 1, y ∈ (algebraMap F K).range
  D : finrank F K + ch.mq 0 + 1 ≤ 2 * C.N 0
  Edeg : mrArity rs 0 * (finrank F K - 1 + (Pq 1).card) + 1 < 2 * C.N 0 - 1
  Pt : ∀ k : Fin R, ∀ y ∈ Pq ((k : ℕ) + 1), s k * y ∈ rollPts ch k
  nW : ∀ k : Fin R, (rollDeg C k - 1) * mrSeg rs 0 ((k : ℕ) + 1) < 2 * C.N 0 - 1

/-- The FRI part of the view for the folding schedule `rs`. -/
abbrev FriPart (rs : List (ℕ × K)) (Q : ℕ → Set K) (Pq : ℕ → Finset K) : Type :=
  ((j : Fin rs.length) → Q j → K) × ((i : Fin rs.length) → Pq ((i : ℕ) + 1) → K) × K[X]

/-- The multi-arity FRI view map. -/
noncomputable def friMap (rs : List (ℕ × K)) (c : ℕ → K) (Q : ℕ → Set K) (Pq : ℕ → Finset K)
    (s : Fin R → K) : K[X] → (Fin R → K[X]) → FriPart rs Q Pq :=
  fun G Wf => multiRollView rs c Q Pq (mrRescale s Wf) G

omit [DecidableEq F] [Fintype F] [Fintype K] in
/-- A nonzero base-field polynomial that splits over `F` does not vanish outside `F`. -/
theorem aeval_ne_zero_of_splits_gen {f : F[X]} (hsplit : f.Splits) (hf : f ≠ 0) {ζ : K}
    (hζ : ζ ∉ (algebraMap F K).range) : aeval ζ f ≠ 0 := by
  intro h0
  apply hζ
  refine hsplit.mem_range_of_isRoot hf ?_
  rwa [IsRoot.def, eval_map_algebraMap]

/-- **Zero knowledge averaged over `(ζ, β₀)`.** For `ζ, β₀` uniform and independent on a cubic
extension `K` of `F` (`q = |F|`), a first arity `2 ^ j ≥ 2`, the remaining challenge data any
functions of `(ζ, β₀)`, and `X ^ N - 1` and the quotient denominators split over `F`: for every
`[0,1]`-valued test `T` of the view, the average over `(ζ, β₀)` of
`|E[T(honest view)] - E[T(simulated view)]|` is at most `1 / q² + 2 / q³ + εrest`, where
`εrest` bounds the probability that the conditions `FriRest` fail. The simulator `assemble`
receives the challenges only. -/
theorem hiding_hvzk_heights_fri_avg [FiniteDimensional F K] (hfin : finrank F K = 3)
    {C : HCircuit F K d n w S P R} {t : Fin n → Fin w → F[X]} {A₀ : Fin P → K}
    (hC : HShapeOk C) (hon : HHonest C t A₀) (hR : 0 < R)
    (hNsplit : ∀ h, (X ^ C.N h - 1 : F[X]).Splits) (hDsplit : ∀ c, (C.Den c).Splits)
    (chOf : K → HChal C WR) (hchζ : ∀ ζ, (chOf ζ).ζ = ζ)
    (rsOf : K → K → List (ℕ × K)) (hβ₀ : ∀ ζ β, mrChal (rsOf ζ β) 0 = β)
    {j : ℕ} (hj : 1 ≤ j) (hA : ∀ ζ β, mrArity (rsOf ζ β) 0 = 2 ^ j)
    (cOf : K → K → ℕ → K) (Q : K → K → ℕ → Set K) (Pq : K → K → ℕ → Finset K)
    (s : K → K → Fin R → K) {εrest : ℝ}
    (hε : unifProb (fun x : K × K => x) (fun x =>
      ¬ FriRest C (chOf x.1) (rsOf x.1 x.2) (Q x.1 x.2) (Pq x.1 x.2) (s x.1 x.2)) ≤ εrest)
    (T : (ζ β : K) → HView (chOf ζ) (FriPart (rsOf ζ β) (Q ζ β) (Pq ζ β)) → ℝ)
    (hT0 : ∀ ζ β v, 0 ≤ T ζ β v) (hT1 : ∀ ζ β v, T ζ β v ≤ 1) :
    unifExpect (fun x : K × K => x) (fun x =>
      |unifExpect (realView C (chOf x.1)
          (friMap (rsOf x.1 x.2) (cOf x.1 x.2) (Q x.1 x.2) (Pq x.1 x.2) (s x.1 x.2)) t A₀)
          (T x.1 x.2) -
        unifExpect (assemble (chOf x.1)
          (friMap (rsOf x.1 x.2) (cOf x.1 x.2) (Q x.1 x.2) (Pq x.1 x.2) (s x.1 x.2)))
          (T x.1 x.2)|) ≤
      1 / (Fintype.card F : ℝ) ^ 2 + 2 / (Fintype.card F : ℝ) ^ 3 + εrest := by
  classical
  set q := Fintype.card F with hq
  have hK : Fintype.card K = q ^ 3 := by rw [Module.card_eq_pow_finrank (K := F), hfin]
  set Dv : K × K → ℝ := fun x =>
    |unifExpect (realView C (chOf x.1)
        (friMap (rsOf x.1 x.2) (cOf x.1 x.2) (Q x.1 x.2) (Pq x.1 x.2) (s x.1 x.2)) t A₀)
        (T x.1 x.2) -
      unifExpect (assemble (chOf x.1)
        (friMap (rsOf x.1 x.2) (cOf x.1 x.2) (Q x.1 x.2) (Pq x.1 x.2) (s x.1 x.2)))
        (T x.1 x.2)| with hDv
  set img := Finset.univ.image (algebraMap F K) with himg
  set E : K × K → Prop := fun x =>
    ¬ FriRest C (chOf x.1) (rsOf x.1 x.2) (Q x.1 x.2) (Pq x.1 x.2) (s x.1 x.2) with hE
  -- the advantage vanishes on good challenges
  have hgood : ∀ x : K × K, x.1 ∉ img → (conjQuot F x.1).eval x.2 ≠ 0 → ¬ E x → Dv x = 0 := by
    rintro ⟨ζ, β⟩ h1 h2 h3
    simp only [hE, not_not] at h3
    simp only at h1 h2
    have hζ : ζ ∉ (algebraMap F K).range := by
      rintro ⟨a, rfl⟩
      exact h1 (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    have hG : HGood C (chOf ζ) :=
      { ζ_out := by rw [hchζ]; exact hζ
        ζ_N := fun h hN => by
          have hne : (X ^ C.N h - 1 : F[X]) ≠ 0 := by
            simpa using X_pow_sub_C_ne_zero (hC.N_pos h) (1 : F)
          apply aeval_ne_zero_of_splits_gen (hNsplit h) hne hζ
          rw [hchζ] at hN
          simp [hN]
        xs_inj := h3.xs_inj
        xs_N := h3.xs_N
        den_ζ := fun c => by
          rw [hchζ]; exact aeval_ne_zero_of_splits_gen (hDsplit c) (hC.denMonic c).ne_zero hζ
        den_x := h3.den_x
        span := h3.span
        count := h3.count
        one_nmem := h3.one_nmem
        mask_count := h3.mask_count }
    have hβ : (conjQuot F (chOf ζ).ζ).eval (mrChal (rsOf ζ β) 0) ≠ 0 := by
      rw [hchζ, hβ₀]; exact h2
    have hinj : Set.InjOn (fun ρ => ρ ^ mrArity (rsOf ζ β) 0)
        {ρ | ρ ∈ (conjQuot F (chOf ζ).ζ).roots} := by
      rw [hA, hchζ]; exact injOn_pow_two_pow_conjQuot hfin hζ j
    have hdisj : ∀ ρ ∈ (conjQuot F (chOf ζ).ζ).roots,
        ρ ^ mrArity (rsOf ζ β) 0 ∉ Pq ζ β 1 := by
      rw [hA, hchζ]; exact pow_two_pow_conjQuot_not_mem hfin hζ j _ h3.base
    have hA2 : 2 ≤ mrArity (rsOf ζ β) 0 := by
      rw [hA]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    have heq := hiding_hvzk_heights_fri hC hG hon h3.len hR h3.pos hA2 (cOf ζ β) (Q ζ β)
      (Pq ζ β) h3.QP h3.xQ hβ hinj hdisj h3.D h3.Edeg (s ζ β) h3.Pt h3.nW
    simp only [hDv]
    rw [abs_eq_zero, sub_eq_zero]
    exact unifExpect_eq_of_unifMass_eq' heq (T ζ β)
  -- the advantage is at most `1` everywhere
  have hle1 : ∀ x : K × K, Dv x ≤ 1 := by
    intro x
    obtain ⟨a0, a1⟩ := unifExpect_nonneg_le_one (realView C (chOf x.1)
        (friMap (rsOf x.1 x.2) (cOf x.1 x.2) (Q x.1 x.2) (Pq x.1 x.2) (s x.1 x.2)) t A₀)
      (hT0 x.1 x.2) (hT1 x.1 x.2)
    obtain ⟨b0, b1⟩ := unifExpect_nonneg_le_one (assemble (chOf x.1)
        (friMap (rsOf x.1 x.2) (cOf x.1 x.2) (Q x.1 x.2) (Pq x.1 x.2) (s x.1 x.2)))
      (hT0 x.1 x.2) (hT1 x.1 x.2)
    simp only [hDv]
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hDv0 : ∀ x, 0 ≤ Dv x := fun x => abs_nonneg _
  -- pointwise union bound
  have hpt : ∀ x : K × K, Dv x ≤ (if x.1 ∈ img then (1 : ℝ) else 0) +
      (if (conjQuot F x.1).eval x.2 = 0 then (1 : ℝ) else 0) + (if E x then (1 : ℝ) else 0) := by
    intro x
    have h1 := hle1 x
    split_ifs <;> first | linarith | (rw [hgood x ‹_› ‹_› ‹_›]; norm_num)
  -- the three bad events
  have hf : (Finset.univ.filter fun ζ : K => ζ ∈ img) = img := by ext; simp
  have hs1 : ∑ x : K × K, (if x.1 ∈ img then (1 : ℝ) else 0) = (q ^ 3 * q : ℕ) := by
    calc ∑ x : K × K, (if x.1 ∈ img then (1 : ℝ) else 0)
        = ∑ ζ : K, ∑ _β : K, (if ζ ∈ img then (1 : ℝ) else 0) := Fintype.sum_prod_type _
      _ = ∑ ζ : K, (Fintype.card K : ℝ) * (if ζ ∈ img then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun ζ _ => by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card K : ℝ) * (Finset.univ.filter fun ζ : K => ζ ∈ img).card := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ = _ := by
          rw [hf, himg, Finset.card_image_of_injective _ (algebraMap F K).injective,
            Finset.card_univ, hK]
          push_cast
          ring
  have hs2 : ∑ x : K × K, (if (conjQuot F x.1).eval x.2 = 0 then (1 : ℝ) else 0) ≤
      (q ^ 3 * 2 : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_boole]
    have hb : ∀ ζ : K, ((Finset.univ.filter fun β : K => (conjQuot F ζ).eval β = 0).card : ℝ)
        ≤ 2 := by
      intro ζ
      have h2 : (Finset.univ.filter fun β : K => (conjQuot F ζ).eval β = 0).card ≤ 2 :=
        (card_conjQuot_eval_eq_zero_le (F := F) ζ).trans (by simp [hfin])
      exact_mod_cast h2
    calc _ ≤ ∑ _ζ : K, (2 : ℝ) := Finset.sum_le_sum fun ζ _ => hb ζ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, hK, nsmul_eq_mul]; push_cast; ring
  have hs3 : (∑ x : K × K, (if E x then (1 : ℝ) else 0)) / (Fintype.card (K × K) : ℝ) ≤
      εrest := by
    refine le_trans (le_of_eq ?_) hε
    unfold unifProb
    congr 1
    exact Finset.sum_congr rfl fun x _ => by convert rfl
  -- combine
  have hcardKK : (Fintype.card (K × K) : ℝ) = (q : ℝ) ^ 6 := by
    rw [Fintype.card_prod, hK]; push_cast; ring
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ x : K × K, Dv x ≤ (q ^ 3 * q : ℕ) + (q ^ 3 * 2 : ℕ) +
      ∑ x : K × K, (if E x then (1 : ℝ) else 0) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs1] at h
    linarith [hs2]
  show (∑ x : K × K, Dv x) / (Fintype.card (K × K) : ℝ) ≤ _
  rw [hcardKK] at hs3 ⊢
  have h6 : (0 : ℝ) < (q : ℝ) ^ 6 := by positivity
  rw [div_le_iff₀ h6]
  rw [div_le_iff₀ h6] at hs3
  have e1 : (1 / (q : ℝ) ^ 2 + 2 / (q : ℝ) ^ 3) * (q : ℝ) ^ 6 =
      ((q ^ 3 * q : ℕ) : ℝ) + ((q ^ 3 * 2 : ℕ) : ℝ) := by
    push_cast
    field_simp
  calc ∑ x : K × K, Dv x
      ≤ (q ^ 3 * q : ℕ) + (q ^ 3 * 2 : ℕ) + ∑ x : K × K, (if E x then (1 : ℝ) else 0) := hsum
    _ ≤ (1 / (q : ℝ) ^ 2 + 2 / (q : ℝ) ^ 3) * (q : ℝ) ^ 6 + εrest * (q : ℝ) ^ 6 := by
        rw [e1]; linarith
    _ = _ := by ring

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 200000 in
/-- `hiding_hvzk_heights_fri_avg` for `Fp3Model / GoldilocksField`: the averaged advantage is at
most `1 / p² + 2 / p³ + εrest`. -/
theorem hiding_hvzk_heights_fri_avg_fp3
    {C : HCircuit GoldilocksField Fp3Model d n w S P R} {t : Fin n → Fin w → GoldilocksField[X]}
    {A₀ : Fin P → Fp3Model} (hC : HShapeOk C) (hon : HHonest C t A₀) (hR : 0 < R)
    (hNsplit : ∀ h, (X ^ C.N h - 1 : GoldilocksField[X]).Splits)
    (hDsplit : ∀ c, (C.Den c).Splits)
    (chOf : Fp3Model → HChal C WR) (hchζ : ∀ ζ, (chOf ζ).ζ = ζ)
    (rsOf : Fp3Model → Fp3Model → List (ℕ × Fp3Model))
    (hβ₀ : ∀ ζ β, mrChal (rsOf ζ β) 0 = β)
    {j : ℕ} (hj : 1 ≤ j) (hA : ∀ ζ β, mrArity (rsOf ζ β) 0 = 2 ^ j)
    (cOf : Fp3Model → Fp3Model → ℕ → Fp3Model) (Q : Fp3Model → Fp3Model → ℕ → Set Fp3Model)
    (Pq : Fp3Model → Fp3Model → ℕ → Finset Fp3Model) (s : Fp3Model → Fp3Model → Fin R → Fp3Model)
    {εrest : ℝ}
    (hε : unifProb (fun x : Fp3Model × Fp3Model => x) (fun x =>
      ¬ FriRest C (chOf x.1) (rsOf x.1 x.2) (Q x.1 x.2) (Pq x.1 x.2) (s x.1 x.2)) ≤ εrest)
    (T : (ζ β : Fp3Model) → HView (chOf ζ) (FriPart (rsOf ζ β) (Q ζ β) (Pq ζ β)) → ℝ)
    (hT0 : ∀ ζ β v, 0 ≤ T ζ β v) (hT1 : ∀ ζ β v, T ζ β v ≤ 1) :
    unifExpect (fun x : Fp3Model × Fp3Model => x) (fun x =>
      |unifExpect (realView C (chOf x.1)
          (friMap (rsOf x.1 x.2) (cOf x.1 x.2) (Q x.1 x.2) (Pq x.1 x.2) (s x.1 x.2)) t A₀)
          (T x.1 x.2) -
        unifExpect (assemble (chOf x.1)
          (friMap (rsOf x.1 x.2) (cOf x.1 x.2) (Q x.1 x.2) (Pq x.1 x.2) (s x.1 x.2)))
          (T x.1 x.2)|) ≤
      1 / (Goldilocks.order : ℝ) ^ 2 + 2 / (Goldilocks.order : ℝ) ^ 3 + εrest := by
  have h := hiding_hvzk_heights_fri_avg finrank_fp3Model hC hon hR hNsplit hDsplit chOf hchζ
    rsOf hβ₀ hj hA cOf Q Pq s hε T hT0 hT1
  rwa [ZMod.card] at h

end CertiFri.Zk.HidingHeights
