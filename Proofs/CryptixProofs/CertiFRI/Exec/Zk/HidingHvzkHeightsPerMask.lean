import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeightsPerFri

/-!
# Per-circuit widths and slices, with per-mask point sets

`hiding_hvzk_heights` samples every boundary mask column on `MPts`, the points of every layer
that holds a circuit, because the numerator `C.Num c` of any circuit may read any mask column.
In the shipped protocol the circuit at position `pos` reads only the masks `pos` and `pos - 1`
(`Stark.maskedDeltaScaled`), so a mask column is evaluated, in the quotients the verifier opens,
only at the points of the layers of the circuits that read it.

Here the circuit reads only the masks `p` with `rd c p` (`ReadsOnly`: no other mask variable
occurs in `C.Num c A`). The simulator samples mask `p` on `MPtsP ch rd p`, the points of the mask
layer and of the layers of the circuits that read `p`; a circuit's slice values at its own points
read the sampled values of the masks it reads and `0` for the others, which its numerator does
not see. The good-challenge condition `HGoodM` is `HGood` with the mask conditions per mask
(`one_nmem`, `mask_count` on `MPtsP ch rd p`); every other step is that of `hiding_hvzk_heights`.

* `hiding_hvzk_heights_per_mask`, `hiding_hvzk_heights_per_fri_mask`: the honest view and the
  simulator's view have the same distribution, every circuit with its own width and slices.
* `HGood.toM`: `HGood` gives `HGoodM` for every reading, `MPtsP ch rd p ⊆ MPts ch`.
-/

namespace Cryptix.CertiFRI.Zk.HidingHeightsPerMask

open Cryptix.CertiFRI.Zk Cryptix.CertiFRI.Zk.HidingHeightsPer Polynomial Module
open Cryptix.CertiFRI.Zk.HidingHeights (RollSim eval_deepBatch_congr accEquiv)
open Cryptix.CertiFRI.Zk.HidingMulti (numPolyM numAtM eval_coordPoly_quotM aeval_coordPoly_quot_eqM)
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {d n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ}

/-! ## The reading of the masks -/

/-- Circuit `c` reads only the mask columns `p` with `rd c p`: no other mask variable occurs in
its numerator. -/
def ReadsOnly (C : HCircuitPer F K d n w S P R) (rd : Fin n → Fin P → Prop) : Prop :=
  ∀ c A (pj : Fin P × Fin d), ¬ rd c pj.1 →
    (Sum.inr pj : (Fin (w c) ⊕ Fin (w c)) ⊕ (Fin P × Fin d)) ∉ (C.Num c A).vars

variable (rd : Fin n → Fin P → Prop) [DecidableRel rd]

/-- The points at which mask `p` is needed: its own layer's points and the points of the layer
of every circuit that reads it. -/
noncomputable def MPtsP [DecidableEq F] {C : HCircuitPer F K d n w S P R} (ch : HChal C WR)
    (p : Fin P) : Finset F :=
  Finset.univ.image (ch.xs C.lm) ∪
    (Finset.univ.filter fun c => rd c p).biUnion fun c => Finset.univ.image (ch.xs (C.lay c))

theorem mem_MPtsP_lm [DecidableEq F] {C : HCircuitPer F K d n w S P R} (ch : HChal C WR)
    (p : Fin P) (ℓ : Fin (ch.mq C.lm)) : ch.xs C.lm ℓ ∈ MPtsP rd ch p :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ))

theorem mem_MPtsP_c [DecidableEq F] {C : HCircuitPer F K d n w S P R} (ch : HChal C WR)
    {c : Fin n} {p : Fin P} (hc : rd c p) (ℓ : Fin (ch.mq (C.lay c))) :
    ch.xs (C.lay c) ℓ ∈ MPtsP rd ch p :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)⟩)

theorem MPtsP_subset [DecidableEq F] {C : HCircuitPer F K d n w S P R} (ch : HChal C WR)
    (p : Fin P) : MPtsP rd ch p ⊆ MPts ch := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_left _ hx
  · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hc⟩)

/-- The simulator's uniform sample: as `HCore`, with mask `p` sampled on `MPtsP ch rd p`. -/
abbrev HCoreM [DecidableEq F] {C : HCircuitPer F K d n w S P R} (ch : HChal C WR) : Type :=
  ((((c : Fin n) → Fin (w c) → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) ×
      ((p : Fin P) → (Fin d → K × ({x // x ∈ MPtsP rd ch p} → F)) × K)) ×
    ((c : Fin n) → Fin d → Fin (S c - 1) → K × (Fin (ch.mq (C.lay c)) → F))) ×
    (Opn ch × UVec ch)

noncomputable instance instFintypeHCoreM [DecidableEq F] [Fintype F] [Fintype K]
    {C : HCircuitPer F K d n w S P R} (ch : HChal C WR) : Fintype (HCoreM rd ch) := by
  haveI : Fintype ((c : Fin n) → Fin (w c) → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) :=
    inferInstance
  haveI : Fintype ((p : Fin P) → (Fin d → K × ({x // x ∈ MPtsP rd ch p} → F)) × K) :=
    inferInstance
  haveI : Fintype ((c : Fin n) → Fin d → Fin (S c - 1) → K × (Fin (ch.mq (C.lay c)) → F)) :=
    inferInstance
  haveI : Fintype (Opn ch) :=
    inferInstanceAs (Fintype ((Fin WR → K) × (Fin WR → Fin (ch.mq 0) → F)))
  haveI : Fintype (UVec ch) :=
    inferInstanceAs (Fintype (Fin (2 * C.N 0 - (finrank F K + ch.mq 0)) → K))
  unfold HCoreM
  infer_instance

/-- The column openings of a core sample. -/
def coreColsM [DecidableEq F] {C : HCircuitPer F K d n w S P R} (ch : HChal C WR)
    (core : HCoreM rd ch) : (c : Fin n) → Fin (w c) → K × K × (Fin (ch.mq (C.lay c)) → F) :=
  fun c i => ((core.1.1.1 c i).1, (core.1.1.1 c i).2.1,
    fun ℓ => (core.1.1.1 c i).2.2 ⟨ch.xs (C.lay c) ℓ, mem_ptSetL_x ch _ ℓ⟩)

/-- The mask openings of a core sample. -/
def coreMaskM [DecidableEq F] {C : HCircuitPer F K d n w S P R} (ch : HChal C WR)
    (core : HCoreM rd ch) : Fin P → Fin d → K × (Fin (ch.mq C.lm) → F) :=
  fun p j => (((core.1.1.2 p).1 j).1, fun ℓ => ((core.1.1.2 p).1 j).2 ⟨ch.xs C.lm ℓ,
    mem_MPtsP_lm rd ch p ℓ⟩)

/-- The published accumulators of a core sample. -/
def coreAccM [DecidableEq F] {C : HCircuitPer F K d n w S P R} (ch : HChal C WR)
    (core : HCoreM rd ch) : Fin P → K :=
  fun p => (core.1.1.2 p).2

/-- The value of mask column `pj` at point `ℓ` of the layer of circuit `c`, if `c` reads it. -/
noncomputable def coreMaskAt [DecidableEq F] {C : HCircuitPer F K d n w S P R} (ch : HChal C WR)
    (core : HCoreM rd ch) (c : Fin n) (ℓ : Fin (ch.mq (C.lay c))) (pj : Fin P × Fin d) : F :=
  if h : rd c pj.1 then ((core.1.1.2 pj.1).1 pj.2).2 ⟨ch.xs (C.lay c) ℓ, mem_MPtsP_c rd ch h ℓ⟩
  else 0

/-- The slice openings of a core sample: slice `0` of each circuit from its quotient
relation, reading the masks it reads. -/
noncomputable def coreSlicesM [DecidableEq F] [Fintype F] {C : HCircuitPer F K d n w S P R}
    (ch : HChal C WR) (core : HCoreM rd ch) :
    (c : Fin n) → Fin (S c) × Fin d → K × (Fin (ch.mq (C.lay c)) → F) :=
  fun c sj =>
    if h : sj.1.val = 0 then
      (aeval ch.ζ (coordPoly C.basis sj.2
          (numPolyM (C.g (C.lay c)) (C.Num c (coreAccM rd ch core))
              (fun i => lift2 ch (C.lay c) (coreColsM rd ch core c i))
              (fun pj => lift1 ch C.lm (coreMaskM rd ch core pj.1 pj.2)) *
            (denInv ch.ζ (C.Den c)).map (algebraMap F K))) -
        ∑ s : Fin (S c - 1), ch.ζ ^ ((s.val + 1) * C.N (C.lay c)) * (core.1.2 c sj.2 s).1,
       fun ℓ => C.basis.repr (numAtM (C.Num c (coreAccM rd ch core)) (ch.xs (C.lay c) ℓ)
            (fun i => (core.1.1.1 c i).2.2 ⟨ch.xs (C.lay c) ℓ, mem_ptSetL_x ch _ ℓ⟩)
            (fun i => (core.1.1.1 c i).2.2
              ⟨C.g (C.lay c) * ch.xs (C.lay c) ℓ, mem_ptSetL_gx ch _ ℓ⟩)
            (coreMaskAt rd ch core c ℓ) *
            (algebraMap F K ((C.Den c).eval (ch.xs (C.lay c) ℓ)))⁻¹) sj.2 -
          ∑ s : Fin (S c - 1), ch.xs (C.lay c) ℓ ^ ((s.val + 1) * C.N (C.lay c)) *
            (core.1.2 c sj.2 s).2 ℓ)
    else core.1.2 c sj.2 ⟨sj.1.val - 1, by omega⟩

/-- The opened values of a core sample. -/
noncomputable def corePreM [DecidableEq F] [Fintype F] {C : HCircuitPer F K d n w S P R}
    (ch : HChal C WR) (core : HCoreM rd ch) : Pre ch :=
  (coreColsM rd ch core, coreSlicesM rd ch core, coreMaskM rd ch core,
    coreAccM rd ch core)

/-- **The simulator with per-mask point sets.** -/
noncomputable def assembleM [DecidableEq F] [Fintype F] {β : Type}
    {C : HCircuitPer F K d n w S P R} (ch : HChal C WR) (V : K[X] → (Fin R → K[X]) → β)
    (core : HCoreM rd ch) : HView ch β :=
  (corePreM rd ch core, core.2.1, simFri ch V (corePreM rd ch core) core.2.1 core.2.2)

/-- Good challenges, with the mask conditions per mask. -/
structure HGoodM [DecidableEq F] (C : HCircuitPer F K d n w S P R) (ch : HChal C WR) : Prop where
  ζ_out : ch.ζ ∉ (algebraMap F K).range
  ζ_N : ∀ h, ch.ζ ^ C.N h ≠ 1
  xs_inj : ∀ h, Function.Injective (ch.xs h)
  xs_N : ∀ h ℓ, ch.xs h ℓ ^ C.N h ≠ 1
  den_ζ : ∀ c, aeval ch.ζ (C.Den c) ≠ 0
  den_x : ∀ c ℓ, (C.Den c).eval (ch.xs (C.lay c) ℓ) ≠ 0
  span : Submodule.span F (Set.range ch.cR) = ⊤
  count : ∀ h, 2 * finrank F K + (ptSetL ch h).card ≤ C.N h
  one_nmem : ∀ p, (1 : F) ∉ MPtsP rd ch p
  mask_count : ∀ p, finrank F K + (MPtsP rd ch p).card + 1 ≤ 2 * C.N C.lm

/-- `HGood` gives `HGoodM` for every reading of the masks. -/
theorem HGood.toM [DecidableEq F] {C : HCircuitPer F K d n w S P R} {ch : HChal C WR}
    (hG : HGood C ch) : HGoodM rd C ch where
  ζ_out := hG.ζ_out
  ζ_N := hG.ζ_N
  xs_inj := hG.xs_inj
  xs_N := hG.xs_N
  den_ζ := hG.den_ζ
  den_x := hG.den_x
  span := hG.span
  count := hG.count
  one_nmem p h := hG.one_nmem (MPtsP_subset rd ch p h)
  mask_count p := by
    have := Finset.card_le_card (MPtsP_subset rd ch p)
    have := hG.mask_count
    omega

/-! ## Auxiliary facts -/

section Proofs

variable {rd} {C : HCircuitPer F K d n w S P R} {ch : HChal C WR}

theorem HGoodM.ζ_ne_zero [DecidableEq F] (hG : HGoodM rd C ch) : ch.ζ ≠ 0 :=
  fun h => hG.ζ_out ⟨0, by simp [h]⟩

theorem HGoodM.natDegree_minpoly [DecidableEq F] [Fintype K] (hC : HShapeOk C)
    (hG : HGoodM rd C ch) : (minpoly F ch.ζ).natDegree = finrank F K :=
  natDegree_minpoly_of_prime hC.prime hG.ζ_out

theorem HGoodM.zg_out [DecidableEq F] (hC : HShapeOk C) (hG : HGoodM rd C ch)
    (h : Fin (R + 1)) : zg ch h ∉ (algebraMap F K).range :=
  mul_not_mem_range (hC.g_ne h) hG.ζ_out

theorem HGoodM.pair_natDegree [DecidableEq F] [Fintype K] (hC : HShapeOk C)
    (hG : HGoodM rd C ch) (h : Fin (R + 1)) :
    ∀ i, (minpoly F (![ch.ζ, zg ch h] i)).natDegree = finrank F K := by
  intro i
  fin_cases i
  · exact natDegree_minpoly_of_prime hC.prime hG.ζ_out
  · exact natDegree_minpoly_of_prime hC.prime (hG.zg_out hC h)

theorem HGoodM.pair_ne [DecidableEq F] [Fintype K] (hC : HShapeOk C) (hG : HGoodM rd C ch)
    (h : Fin (R + 1)) :
    ∀ i i', i ≠ i' → minpoly F (![ch.ζ, zg ch h] i) ≠ minpoly F (![ch.ζ, zg ch h] i') := by
  intro i i' hii'
  fin_cases i <;> fin_cases i'
  · exact absurd rfl hii'
  · exact minpoly_mul_ne hG.ζ_ne_zero (hC.g_ne h) (hC.g_pow h)
  · exact (minpoly_mul_ne hG.ζ_ne_zero (hC.g_ne h) (hC.g_pow h)).symm
  · exact absurd rfl hii'

theorem HGoodM.m_le_card [DecidableEq F] (hG : HGoodM rd C ch) (h : Fin (R + 1)) :
    ch.mq h ≤ (ptSetL ch h).card := by
  calc ch.mq h = (Finset.univ.image (ch.xs h)).card := by
        rw [Finset.card_image_of_injective _ (hG.xs_inj h), Finset.card_univ, Fintype.card_fin]
    _ ≤ (ptSetL ch h).card := Finset.card_le_card Finset.subset_union_left

theorem HGoodM.surj2 [DecidableEq F] [Fintype F] [Fintype K] (hC : HShapeOk C)
    (hG : HGoodM rd C ch) (h : Fin (R + 1)) :
    Function.Surjective (evalLin F ![ch.ζ, zg ch h] (ch.xs h) (C.N h)) :=
  evalLin_surjective hC.two_le (hG.pair_natDegree hC h) (hG.pair_ne hC h) (hG.xs_inj h)
    (by have := hG.count h; have := hG.m_le_card h; omega)

theorem HGoodM.surj1 [DecidableEq F] [Fintype F] [Fintype K] (hC : HShapeOk C)
    (hG : HGoodM rd C ch) (h : Fin (R + 1)) :
    Function.Surjective (evalLin F ![ch.ζ] (ch.xs h) (C.N h)) :=
  evalLin_surjective hC.two_le (fun i => by fin_cases i; exact hG.natDegree_minpoly hC)
    (fun i i' h => absurd (Subsingleton.elim i i') h) (hG.xs_inj h)
    (by have := hG.count h; have := hG.m_le_card h; omega)

theorem lift2_agreeM [DecidableEq F] [Fintype F] [Fintype K] (hC : HShapeOk C)
    (hG : HGoodM rd C ch) {h' h : Fin (R + 1)} (hh : h' = h) (f : F[X]) :
    aeval ch.ζ (lift2 ch h' (aeval ch.ζ f, aeval (zg ch h') f, fun ℓ => f.eval (ch.xs h' ℓ))) =
        aeval ch.ζ f ∧
      aeval (zg ch h)
          (lift2 ch h' (aeval ch.ζ f, aeval (zg ch h') f, fun ℓ => f.eval (ch.xs h' ℓ))) =
        aeval (zg ch h) f ∧
      ∀ ℓ, (lift2 ch h' (aeval ch.ζ f, aeval (zg ch h') f, fun ℓ => f.eval (ch.xs h' ℓ))).eval
        (ch.xs h ℓ) = f.eval (ch.xs h ℓ) := by
  subst hh
  exact lift2_spec (hG.surj2 hC h') _

theorem lift1_agreeM [DecidableEq F] [Fintype F] [Fintype K] (hC : HShapeOk C)
    (hG : HGoodM rd C ch) {h' h : Fin (R + 1)} (hh : h' = h) (p : F[X]) :
    aeval ch.ζ (lift1 ch h' (ptView ch h' p)) = aeval ch.ζ p ∧
      ∀ ℓ, (lift1 ch h' (ptView ch h' p)).eval (ch.xs h ℓ) = p.eval (ch.xs h ℓ) := by
  subst hh
  exact lift1_spec (hG.surj1 hC h') _

end Proofs

/-! ## The hybrids and the proof -/

section Main

variable {rd} [DecidableEq F] [Fintype F] [Fintype K] {β : Type} {C : HCircuitPer F K d n w S P R}
  {ch : HChal C WR} {V : K[X] → (Fin R → K[X]) → β} {t : (c : Fin n) → Fin (w c) → F[X]}
  {A₀ : Fin P → K}

/-- **Step 1.** Randomizer resampling at the top. -/
theorem real_eq_hyb1M (hC : HShapeOk C) (hG : HGoodM rd C ch) (hon : HHonest C t A₀)
    (y : HView ch β) :
    unifMass (realView C ch V t A₀) y = unifMass (hyb1 C ch V t A₀) y := by
  let Φ : XRand C → Opn ch × K[X] → HView ch β := fun x oG =>
    (realPre C ch t A₀ x, oG.1, V oG.2 (fun k => realW C ch t A₀ x k.succ))
  let H : XRand C → (Fin WR → Fin (2 * C.N 0) → F) → HView ch β := fun x Rr =>
    Φ x (rOpen ch.ζ (ch.xs 0) Rr, realW C ch t A₀ x 0 + rDeep ch.ζ ch.cR Rr)
  let H' : XRand C → Opn ch × UVec ch → HView ch β := fun x ou =>
    Φ x (ou.1, (realW C ch t A₀ x 0 + maskShift ch.ζ (ch.xs 0) ch.cR ou.1) %ₘ
      maskQuot ch.ζ (ch.xs 0) + maskQuot ch.ζ (ch.xs 0) * polyOfFin ou.2)
  have e1 : realView C ch V t A₀ = fun p => H p.1 p.2 := rfl
  have e2 : hyb1 C ch V t A₀ = fun p => H' p.1 p.2 := rfl
  rw [e1, e2]
  have hD : finrank F K + ch.mq 0 + 1 ≤ 2 * C.N 0 := by
    have := hG.count 0; have := hG.m_le_card 0; have := hC.N_pos 0; omega
  refine unifMass_prod_congr H H' (fun x z => ?_) y
  have key := fun z' => randomizer_mask_simulation (D := 2 * C.N 0) (c := ch.cR) hC.two_le
    (hG.natDegree_minpoly hC) (hG.xs_inj 0) hG.span hD (realW C ch t A₀ x 0)
    (natDegree_realW_lt hC hon x 0) z'
  exact unifMass_comp_eq_of_eq' key (Φ x) z

theorem top_residueM (hC : HShapeOk C) (hG : HGoodM rd C ch) (x : XRand C) (o : Opn ch) :
    (realW C ch t A₀ x 0 + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ maskQuot ch.ζ (ch.xs 0) =
      (simW ch 0 (realPre C ch t A₀ x) + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
        maskQuot ch.ζ (ch.xs 0) := by
  apply modByMonic_eq_of_dvd_sub (maskQuot_monic _ _)
  rw [add_sub_add_right_eq_sub]
  refine maskQuot_dvd_deepBatch_sub hC.two_le (hG.natDegree_minpoly hC) (hG.xs_inj 0)
    (eval_maskQuot_ne_zero (aeval_mul_minpoly_ne_zero hG.ζ_ne_zero (hC.g_ne 0) (hC.g_pow 0))
      (hG.zg_out hC 0)) _ _ _
    (fun ci => (lift2_agreeM hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).1.symm)
    (fun ci => (lift2_agreeM hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).2.1.symm)
    (fun ci ℓ => ((lift2_agreeM hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).2.2 ℓ).symm) ?_ ?_
  · rintro (ck | pj)
    · exact (lift1_agreeM hC hG ck.2 (xSlices C t A₀ x ck.1.1 ck.1.2)).1.symm
    · exact (lift1_agreeM hC hG pj.2 (xMasks x pj.1.1 pj.1.2)).1.symm
  · rintro (ck | pj) ℓ
    · exact ((lift1_agreeM hC hG ck.2 (xSlices C t A₀ x ck.1.1 ck.1.2)).2 ℓ).symm
    · exact ((lift1_agreeM hC hG pj.2 (xMasks x pj.1.1 pj.1.2)).2 ℓ).symm

theorem roll_agreeM (hC : HShapeOk C) (hG : HGoodM rd C ch) (x : XRand C) (h : Fin (R + 1))
    (ℓ : Fin (ch.mq h)) :
    (realW C ch t A₀ x h).eval (algebraMap F K (ch.xs h ℓ)) =
      (simW ch h (realPre C ch t A₀ x)).eval (algebraMap F K (ch.xs h ℓ)) := by
  have hxζ : algebraMap F K (ch.xs h ℓ) ≠ ch.ζ := fun he => hG.ζ_out ⟨_, he⟩
  have hxz : algebraMap F K (ch.xs h ℓ) ≠ zg ch h := fun he => hG.zg_out hC h ⟨_, he⟩
  refine eval_deepBatch_congr _ _ _ hxζ hxz
    (fun ci => (lift2_agreeM hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).1.symm)
    (fun ci => (lift2_agreeM hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).2.1.symm)
    (fun ci => ((lift2_agreeM hC hG ci.2 (xCols C t x ci.1.1 ci.1.2)).2.2 ℓ).symm) ?_ ?_
  · rintro (ck | pj)
    · exact (lift1_agreeM hC hG ck.2 (xSlices C t A₀ x ck.1.1 ck.1.2)).1.symm
    · exact (lift1_agreeM hC hG pj.2 (xMasks x pj.1.1 pj.1.2)).1.symm
  · rintro (ck | pj)
    · exact ((lift1_agreeM hC hG ck.2 (xSlices C t A₀ x ck.1.1 ck.1.2)).2 ℓ).symm
    · exact ((lift1_agreeM hC hG pj.2 (xMasks x pj.1.1 pj.1.2)).2 ℓ).symm

/-- **Step 2.** The FRI part may be computed from the opened values. -/
theorem hyb1_eq_hyb2M (hC : HShapeOk C) (hG : HGoodM rd C ch) (hon : HHonest C t A₀)
    (hRoll : RollSim V (rollPts ch) (rollDeg C) (maskQuot ch.ζ (ch.xs 0))
      (2 * C.N 0 - (finrank F K + ch.mq 0)))
    (y : HView ch β) :
    unifMass (hyb1 C ch V t A₀) y = unifMass (hyb2 C ch V t A₀) y := by
  let H1 : XRand C → Opn ch → UVec ch → HView ch β := fun x o u =>
    (realPre C ch t A₀ x, o,
      V ((realW C ch t A₀ x 0 + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ maskQuot ch.ζ (ch.xs 0) +
        maskQuot ch.ζ (ch.xs 0) * polyOfFin u) (fun k => realW C ch t A₀ x k.succ))
  let H2 : XRand C → Opn ch → UVec ch → HView ch β := fun x o u =>
    (realPre C ch t A₀ x, o, simFri ch V (realPre C ch t A₀ x) o u)
  let G1 : XRand C → Opn ch × UVec ch → HView ch β := fun x ou => H1 x ou.1 ou.2
  let G2 : XRand C → Opn ch × UVec ch → HView ch β := fun x ou => H2 x ou.1 ou.2
  have e1 : hyb1 C ch V t A₀ = fun p => G1 p.1 p.2 := rfl
  have e2 : hyb2 C ch V t A₀ = fun p => G2 p.1 p.2 := rfl
  rw [e1, e2]
  refine unifMass_prod_congr G1 G2 (fun x z => ?_) y
  have g1 : G1 x = fun ou => H1 x ou.1 ou.2 := rfl
  have g2 : G2 x = fun ou => H2 x ou.1 ou.2 := rfl
  rw [g1, g2]
  refine unifMass_prod_congr (H1 x) (H2 x) (fun o z' => ?_) z
  let Ψ : β → HView ch β := fun v => (realPre C ch t A₀ x, o, v)
  have hρ := top_residueM (t := t) (A₀ := A₀) hC hG x o
  have f1 : H1 x o = Ψ ∘ fun u : UVec ch =>
      V ((simW ch 0 (realPre C ch t A₀ x) + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
          maskQuot ch.ζ (ch.xs 0) + maskQuot ch.ζ (ch.xs 0) * polyOfFin u)
        (fun k => realW C ch t A₀ x k.succ) := by
    funext u
    show (realPre C ch t A₀ x, o, V ((realW C ch t A₀ x 0 + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
        maskQuot ch.ζ (ch.xs 0) + maskQuot ch.ζ (ch.xs 0) * polyOfFin u)
        (fun k => realW C ch t A₀ x k.succ)) = (realPre C ch t A₀ x, o, V
        ((simW ch 0 (realPre C ch t A₀ x) + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
          maskQuot ch.ζ (ch.xs 0) + maskQuot ch.ζ (ch.xs 0) * polyOfFin u)
        (fun k => realW C ch t A₀ x k.succ))
    rw [hρ]
  have f2 : H2 x o = Ψ ∘ fun u : UVec ch =>
      V ((simW ch 0 (realPre C ch t A₀ x) + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
          maskQuot ch.ζ (ch.xs 0) + maskQuot ch.ζ (ch.xs 0) * polyOfFin u)
        (fun k => simW ch k.succ (realPre C ch t A₀ x)) := rfl
  rw [f1, f2]
  have hdeg : ((simW ch 0 (realPre C ch t A₀ x) + maskShift ch.ζ (ch.xs 0) ch.cR o) %ₘ
      maskQuot ch.ζ (ch.xs 0)).degree < (maskQuot ch.ζ (ch.xs 0)).degree :=
    degree_modByMonic_lt _ (maskQuot_monic _ _)
  have key := hRoll _ (fun k => realW C ch t A₀ x k.succ)
    (fun k => simW ch k.succ (realPre C ch t A₀ x)) hdeg
    (fun k => natDegree_realW_lt hC hon x k.succ) (fun k => natDegree_simW_lt hC _ k.succ)
    (fun k s hs => by
      obtain ⟨ℓ, rfl⟩ := hs
      exact roll_agreeM hC hG x k.succ ℓ)
  exact unifMass_comp_eq_of_eq' key Ψ z'

variable (rd) in
/-- The mask values and published accumulators determined by the mask coefficients. -/
noncomputable def maskCoreM (C : HCircuitPer F K d n w S P R) (ch : HChal C WR) (A₀ : Fin P → K)
    (u : Fin P → Fin d → Fin (2 * C.N C.lm) → F) :
    (p : Fin P) → (Fin d → K × ({x // x ∈ MPtsP rd ch p} → F)) × K :=
  fun p => (fun j => (aeval ch.ζ (masks u p j), fun x => (masks u p j).eval x.1),
    accs C A₀ (masks u) p)

variable (rd) in
/-- The core sample a hybrid sample determines. -/
noncomputable def coreHybM (C : HCircuitPer F K d n w S P R) (ch : HChal C WR)
    (t : (c : Fin n) → Fin (w c) → F[X]) (A₀ : Fin P → K) (p : HRand ch) : HCoreM rd ch :=
  (((colCore C ch t p.1.1.1, maskCoreM rd C ch A₀ p.1.1.2), tailCore C ch t A₀ p.1.1 p.1.2), p.2)

omit [Fintype F] [Fintype K] in
/-- The numerator at a point of a circuit's layer reads only the masks the circuit reads. -/
theorem numAtM_coreMaskAt (hread : ReadsOnly C rd) (c : Fin n) (A : Fin P → K)
    (p : HRand ch) (ℓ : Fin (ch.mq (C.lay c))) (cur nxt : Fin (w c) → F) :
    numAtM (C.Num c A) (ch.xs (C.lay c) ℓ) cur nxt
        (coreMaskAt rd ch (coreHybM rd C ch t A₀ p) c ℓ) =
      numAtM (C.Num c A) (ch.xs (C.lay c) ℓ) cur nxt
        (fun pj => (xMasks p.1 pj.1 pj.2).eval (ch.xs (C.lay c) ℓ)) := by
  unfold numAtM
  rw [← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom]
  refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
  rcases v with (i | i) | pj
  · rfl
  · rfl
  · show algebraMap F K (coreMaskAt rd ch (coreHybM rd C ch t A₀ p) c ℓ pj) =
      algebraMap F K ((xMasks p.1 pj.1 pj.2).eval (ch.xs (C.lay c) ℓ))
    by_cases hr : rd c pj.1
    · unfold coreMaskAt
      split
      · rfl
      · contradiction
    · exact absurd hv (hread c A pj hr)

theorem coreSlices_coreHybM (hC : HShapeOk C) (hG : HGoodM rd C ch) (hon : HHonest C t A₀)
    (hread : ReadsOnly C rd) (p : HRand ch) :
    coreSlicesM rd ch (coreHybM rd C ch t A₀ p) = sliceView ch (xSlices C t A₀ p.1) := by
  funext c sj
  obtain ⟨s, j⟩ := sj
  have hQ := quot_mul_den hC hon p.1 c
  have hq : (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1)).degree <
      ((S c * C.N (C.lay c) : ℕ) : WithBot ℕ) := hon.qdeg p.1.1.1 p.1.1.2 c
  have hsum := sum_sliceOf_eq (C.N (C.lay c)) (S c) (Hiding.degree_coordPoly_lt C.basis j hq)
  have hl := lift2_spec (hG.surj2 hC (C.lay c))
  have hl1 := lift1_spec (hG.surj1 hC C.lm)
  by_cases h : s.val = 0
  · have hs : s = ⟨0, (hC.S_pos c)⟩ := Fin.ext h
    subst hs
    have hc : coreSlicesM rd ch (coreHybM rd C ch t A₀ p) c (⟨0, (hC.S_pos c)⟩, j) =
        (aeval ch.ζ (coordPoly C.basis j
            (numPolyM (C.g (C.lay c)) (C.Num c (xAcc C A₀ p.1))
                (fun i => lift2 ch (C.lay c) (colView ch (xCols C t p.1) c i))
                (fun pj => lift1 ch C.lm (maskView ch (xMasks p.1) pj.1 pj.2)) *
              (denInv ch.ζ (C.Den c)).map (algebraMap F K))) -
          ∑ s : Fin (S c - 1), ch.ζ ^ ((s.val + 1) * C.N (C.lay c)) *
            aeval ch.ζ (xSlices C t A₀ p.1 c (⟨s.val + 1, by omega⟩, j)),
         fun ℓ => C.basis.repr (numAtM (C.Num c (xAcc C A₀ p.1)) (ch.xs (C.lay c) ℓ)
              (fun i => (xCols C t p.1 c i).eval (ch.xs (C.lay c) ℓ))
              (fun i => (xCols C t p.1 c i).eval (C.g (C.lay c) * ch.xs (C.lay c) ℓ))
              (coreMaskAt rd ch (coreHybM rd C ch t A₀ p) c ℓ) *
              (algebraMap F K ((C.Den c).eval (ch.xs (C.lay c) ℓ)))⁻¹) j -
            ∑ s : Fin (S c - 1), ch.xs (C.lay c) ℓ ^ ((s.val + 1) * C.N (C.lay c)) *
              (xSlices C t A₀ p.1 c (⟨s.val + 1, by omega⟩, j)).eval (ch.xs (C.lay c) ℓ)) := by
      unfold coreSlicesM
      rw [dite_eq_left (show (⟨0, (hC.S_pos c)⟩ : Fin (S c)).val = 0 from rfl)]
      rfl
    rw [hc]
    refine Prod.ext ?_ (funext fun ℓ => ?_)
    · change _ = aeval ch.ζ (baseSlice (C.N (C.lay c)) (S c) (sliceOf (C.N (C.lay c)) (S c)
        (coordPoly C.basis j (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1))))
          (p.1.2 c j) ⟨0, _⟩)
      rw [aeval_baseSlice_zero (C.N (C.lay c)) (S c) (hC.S_pos c)]
      have hA : aeval ch.ζ (coordPoly C.basis j
            (numPolyM (C.g (C.lay c)) (C.Num c (xAcc C A₀ p.1))
                (fun i => lift2 ch (C.lay c) (colView ch (xCols C t p.1) c i))
                (fun pj => lift1 ch C.lm (maskView ch (xMasks p.1) pj.1 pj.2)) *
              (denInv ch.ζ (C.Den c)).map (algebraMap F K))) =
          ∑ s : Fin (S c), ch.ζ ^ (s.val * C.N (C.lay c)) *
            aeval ch.ζ (sliceOf (C.N (C.lay c)) (S c) (coordPoly C.basis j
              (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1))) s) := by
        refine (aeval_coordPoly_quot_eqM C.basis hQ (hG.den_ζ c)
          (fun i => (hl (colView ch (xCols C t p.1) c i)).1.symm)
          (fun i => (hl (colView ch (xCols C t p.1) c i)).2.1.symm)
          (fun pj => (hl1 (maskView ch (xMasks p.1) pj.1 pj.2)).1.symm) j).symm.trans ?_
        conv_lhs => rw [← hsum]
        simp only [map_sum, map_mul, map_pow, aeval_X]
      rw [hA]
      rfl
    · dsimp only
      change _ = (baseSlice (C.N (C.lay c)) (S c) (sliceOf (C.N (C.lay c)) (S c)
        (coordPoly C.basis j (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1))))
          (p.1.2 c j)
          ⟨0, _⟩).eval (ch.xs (C.lay c) ℓ)
      rw [eval_baseSlice_zero (C.N (C.lay c)) (S c) (hC.S_pos c), numAtM_coreMaskAt hread]
      have hA : C.basis.repr (numAtM (C.Num c (xAcc C A₀ p.1)) (ch.xs (C.lay c) ℓ)
              (fun i => (xCols C t p.1 c i).eval (ch.xs (C.lay c) ℓ))
              (fun i => (xCols C t p.1 c i).eval (C.g (C.lay c) * ch.xs (C.lay c) ℓ))
              (fun pj => (xMasks p.1 pj.1 pj.2).eval (ch.xs (C.lay c) ℓ)) *
              (algebraMap F K ((C.Den c).eval (ch.xs (C.lay c) ℓ)))⁻¹) j =
          ∑ s : Fin (S c), ch.xs (C.lay c) ℓ ^ (s.val * C.N (C.lay c)) *
            (sliceOf (C.N (C.lay c)) (S c) (coordPoly C.basis j
              (quot C c (xAcc C A₀ p.1) (xCols C t p.1 c) (xMasks p.1))) s).eval
                (ch.xs (C.lay c) ℓ) := by
        refine (eval_coordPoly_quotM C.basis (C.g (C.lay c)) (C.Num c (xAcc C A₀ p.1))
          (xCols C t p.1 c) (fun pj => xMasks p.1 pj.1 pj.2) hQ (hG.den_x c ℓ) j).symm.trans ?_
        conv_lhs => rw [← hsum]
        simp only [eval_finsetSum, eval_mul, eval_pow, eval_X]
      rw [hA]
      rfl
  · have hlt : s.val - 1 < S c - 1 := by have := s.isLt; omega
    have hc : coreSlicesM rd ch (coreHybM rd C ch t A₀ p) c (s, j) =
        sliceView ch (xSlices C t A₀ p.1) c (⟨s.val - 1 + 1, by omega⟩, j) := by
      unfold coreSlicesM
      rw [dite_eq_right (show ¬ (s, j).1.val = 0 from h)]
      rfl
    rw [hc]
    have hs : (⟨s.val - 1 + 1, by omega⟩ : Fin (S c)) = s := Fin.ext (by
      show s.val - 1 + 1 = s.val
      omega)
    rw [hs]

theorem corePre_coreHybM (hC : HShapeOk C) (hG : HGoodM rd C ch) (hon : HHonest C t A₀)
    (hread : ReadsOnly C rd) (p : HRand ch) :
    corePreM rd ch (coreHybM rd C ch t A₀ p) = realPre C ch t A₀ p.1 := by
  have h := coreSlices_coreHybM hC hG hon hread p
  have e : corePreM rd ch (coreHybM rd C ch t A₀ p) =
      (colView ch (xCols C t p.1), coreSlicesM rd ch (coreHybM rd C ch t A₀ p),
        maskView ch (xMasks p.1), xAcc C A₀ p.1) := rfl
  rw [e, h]
  rfl

/-- **Step 3.** The second hybrid is the simulator applied to the core sample it
determines. -/
theorem hyb2_eq_assembleM (hC : HShapeOk C) (hG : HGoodM rd C ch) (hon : HHonest C t A₀)
    (hread : ReadsOnly C rd) :
    hyb2 C ch V t A₀ = assembleM rd ch V ∘ coreHybM rd C ch t A₀ := by
  funext p
  have hA : assembleM rd ch V (coreHybM rd C ch t A₀ p) =
      (corePreM rd ch (coreHybM rd C ch t A₀ p), p.2.1,
        simFri ch V (corePreM rd ch (coreHybM rd C ch t A₀ p)) p.2.1 p.2.2) := rfl
  rw [Function.comp_apply, hA, corePre_coreHybM hC hG hon hread p]
  rfl

omit [Fintype F] [Fintype K] in
theorem pow_ne_one_of_mem_ptSetLM (hC : HShapeOk C) (hG : HGoodM rd C ch) (h : Fin (R + 1)) :
    ∀ x ∈ ptSetL ch h, x ^ C.N h ≠ 1 := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hx
    exact hG.xs_N h ℓ
  · obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hx
    rw [mul_pow, hC.g_N h, one_mul]
    exact hG.xs_N h ℓ

theorem tvCol_uniformM (hC : HShapeOk C) (hG : HGoodM rd C ch) (h : Fin (R + 1)) (t₀ : F[X]) :
    IsUniformPushforward (fun r : Fin (C.N h) → F =>
      ((aeval ch.ζ (blindBase (C.N h) t₀ r), aeval (zg ch h) (blindBase (C.N h) t₀ r),
        fun x : {x // x ∈ ptSetL ch h} => (blindBase (C.N h) t₀ r).eval x.1) :
        K × K × ({x // x ∈ ptSetL ch h} → F))) := by
  let enum : Fin (ptSetL ch h).card → F := fun k => ((ptSetL ch h).equivFin.symm k).1
  have henum : Function.Injective enum :=
    Subtype.val_injective.comp (ptSetL ch h).equivFin.symm.injective
  have hu := blind_eval_zeta_succ_uniform t₀ (xs := enum) hC.prime hG.ζ_out (hC.g_ne h)
    (hC.g_pow h) henum (hG.count h) (hG.ζ_N h) (hC.g_N h)
    (fun k => pow_ne_one_of_mem_ptSetLM hC hG h _ ((ptSetL ch h).equivFin.symm k).2)
  let E : (Fin 2 → K) × (Fin (ptSetL ch h).card → F) ≃
      K × K × ({x // x ∈ ptSetL ch h} → F) :=
    ((finTwoArrowEquiv K).prodCongr
      (Equiv.arrowCongr (ptSetL ch h).equivFin.symm (Equiv.refl F))).trans
      (Equiv.prodAssoc K K _)
  have h' := isUniformPushforward_comp_equiv hu E
  convert h' using 1
  funext r
  refine Prod.ext rfl (Prod.ext rfl (funext fun x => ?_))
  change _ = (blindBase (C.N h) t₀ r).eval
    ((ptSetL ch h).equivFin.symm ((ptSetL ch h).equivFin x)).1
  rw [Equiv.symm_apply_apply]

/-- The values of mask column `p` at `ζ`, on `MPtsP ch rd p` and at `1` are uniform. -/
theorem mask_eval_uniformM (hC : HShapeOk C) (hG : HGoodM rd C ch) (q : Fin P) :
    IsUniformPushforward (fun r : Fin (2 * C.N C.lm) → F =>
      ((aeval ch.ζ (polyOfFin r), fun x : {x // x ∈ MPtsP rd ch q} => (polyOfFin r).eval x.1,
        (polyOfFin r).eval 1) : K × ({x // x ∈ MPtsP rd ch q} → F) × F)) := by
  let e := (MPtsP rd ch q).equivFin
  let enum : Fin (MPtsP rd ch q).card → F := fun k => (e.symm k).1
  have henum : Function.Injective enum := Subtype.val_injective.comp e.symm.injective
  have hinj : Function.Injective
      (Fin.cons 1 enum : Fin ((MPtsP rd ch q).card + 1) → F) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, henum⟩
    rintro ⟨k, hk⟩
    exact hG.one_nmem q (by rw [← hk]; exact (e.symm k).2)
  have hsurj : Function.Surjective
      (evalLin F ![ch.ζ] (Fin.cons 1 enum : Fin ((MPtsP rd ch q).card + 1) → F)
        (2 * C.N C.lm)) :=
    evalLin_surjective hC.two_le (fun i => by fin_cases i; exact hG.natDegree_minpoly hC)
      (fun i i' h => absurd (Subsingleton.elim i i') h) hinj
      (by have := hG.mask_count q; omega)
  have hu := isUniformPushforward_of_linear_surj _ hsurj 0
  let E : (Fin 1 → K) × (Fin ((MPtsP rd ch q).card + 1) → F) ≃
      K × ({x // x ∈ MPtsP rd ch q} → F) × F :=
    { toFun := fun v => (v.1 0, fun x => v.2 (e x).succ, v.2 0)
      invFun := fun v => (fun _ => v.1, Fin.cons v.2.2 fun k => v.2.1 (e.symm k))
      left_inv := fun v => by
        refine Prod.ext (funext fun i => ?_) ?_
        · rw [Subsingleton.elim i 0]
        · show Fin.cons (α := fun _ => F) (v.2 0) (fun k => v.2 (e (e.symm k)).succ) = v.2
          simp only [Equiv.apply_symm_apply]
          exact Fin.cons_self_tail v.2
      right_inv := fun v => by
        refine Prod.ext rfl (Prod.ext (funext fun x => ?_) ?_)
        swap
        · show Fin.cons (α := fun _ => F) v.2.2 (fun k => v.2.1 (e.symm k)) 0 = v.2.2
          exact Fin.cons_zero _ _
        show Fin.cons (α := fun _ => F) v.2.2 (fun k => v.2.1 (e.symm k)) (e x).succ = v.2.1 x
        rw [Fin.cons_succ, Equiv.symm_apply_apply] }
  have h' := isUniformPushforward_comp_equiv hu E
  convert h' using 1
  funext r
  show _ = E (0 + evalLin F ![ch.ζ] (Fin.cons 1 enum : Fin ((MPtsP rd ch q).card + 1) → F)
    (2 * C.N C.lm) r)
  rw [zero_add, evalLin_apply]
  refine Prod.ext rfl (Prod.ext (funext fun x => ?_) ?_)
  · show _ = (polyOfFin r).eval (Fin.cons (α := fun _ => F) 1 enum (e x).succ)
    rw [Fin.cons_succ]
    show _ = (polyOfFin r).eval (e.symm (e x)).1
    rw [Equiv.symm_apply_apply]
  · show _ = (polyOfFin r).eval (Fin.cons (α := fun _ => F) 1 enum 0)
    rw [Fin.cons_zero]

/-- The values of mask `p` with its published accumulator are uniform. -/
theorem maskAcc_uniformM (hC : HShapeOk C) (hG : HGoodM rd C ch) (q : Fin P) (a : K) :
    IsUniformPushforward (fun uq : Fin d → Fin (2 * C.N C.lm) → F =>
      (((fun j => (aeval ch.ζ (polyOfFin (uq j)),
          fun x : {x // x ∈ MPtsP rd ch q} => (polyOfFin (uq j)).eval x.1)),
        a + ∑ j, (polyOfFin (uq j)).eval 1 • C.basis j) :
        (Fin d → K × ({x // x ∈ MPtsP rd ch q} → F)) × K)) := by
  have hu := isUniformPushforward_pi (Ω := fun _ : Fin d => Fin (2 * C.N C.lm) → F)
    (α := fun _ => K × ({x // x ∈ MPtsP rd ch q} → F) × F)
    (fun _ r => ((aeval ch.ζ (polyOfFin r),
      fun x : {x // x ∈ MPtsP rd ch q} => (polyOfFin r).eval x.1,
      (polyOfFin r).eval 1) : K × ({x // x ∈ MPtsP rd ch q} → F) × F))
    (fun _ => mask_eval_uniformM hC hG q)
  exact isUniformPushforward_comp_equiv hu (accEquiv C.basis a)

/-- **Step 4.** The core sample a hybrid sample determines is uniform. -/
theorem coreHyb_uniformM (hC : HShapeOk C) (hG : HGoodM rd C ch) :
    IsUniformPushforward (coreHybM rd C ch t A₀) := by
  let _ : Fintype ((c : Fin n) → Fin (w c) → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) :=
    inferInstance
  let _ : Fintype ((p : Fin P) → (Fin d → K × ({x // x ∈ MPtsP rd ch p} → F)) × K) :=
    inferInstance
  let _ : Fintype ((c : Fin n) → Fin d → Fin (S c - 1) → K × (Fin (ch.mq (C.lay c)) → F)) :=
    inferInstance
  have : Nonempty ((((c : Fin n) → Fin (w c) → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) ×
      ((p : Fin P) → (Fin d → K × ({x // x ∈ MPtsP rd ch p} → F)) × K)) ×
      ((c : Fin n) → Fin d → Fin (S c - 1) → K × (Fin (ch.mq (C.lay c)) → F))) :=
    ⟨((fun _ _ => (0, 0, fun _ => 0), fun _ => (fun _ => (0, fun _ => 0), 0)),
      fun _ _ _ => (0, fun _ => 0))⟩
  have : Nonempty (((c : Fin n) → Fin (w c) → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) ×
      ((p : Fin P) → (Fin d → K × ({x // x ∈ MPtsP rd ch p} → F)) × K)) :=
    ⟨(fun _ _ => (0, 0, fun _ => 0), fun _ => (fun _ => (0, fun _ => 0), 0))⟩
  have hcol : IsUniformPushforward (colCore C ch t) :=
    isUniformPushforward_pi (Ω := fun c : Fin n => Fin (w c) → Fin (C.N (C.lay c)) → F)
      (α := fun c => Fin (w c) → K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) _
      (fun c => isUniformPushforward_pi (Ω := fun _ : Fin (w c) => Fin (C.N (C.lay c)) → F)
        (α := fun _ => K × K × ({x // x ∈ ptSetL ch (C.lay c)} → F)) _
        (fun i => tvCol_uniformM hC hG (C.lay c) (t c i)))
  have hmask : IsUniformPushforward (maskCoreM rd C ch A₀) :=
    isUniformPushforward_pi (Ω := fun _ : Fin P => Fin d → Fin (2 * C.N C.lm) → F)
      (α := fun q => (Fin d → K × ({x // x ∈ MPtsP rd ch q} → F)) × K) _
      (fun q => maskAcc_uniformM hC hG q (A₀ q))
  have hev : ∀ h : Fin (R + 1), Function.Surjective (fun r : Fin (C.N h) → F =>
      (aeval ch.ζ (polyOfFin r), fun ℓ => (polyOfFin r).eval (ch.xs h ℓ))) := by
    intro h y
    obtain ⟨r, hr⟩ := hG.surj1 hC h (![y.1], y.2)
    refine ⟨r, ?_⟩
    rw [evalLin_apply] at hr
    refine Prod.ext ?_ (funext fun ℓ => ?_)
    · simpa using congrFun (congrArg Prod.fst hr) 0
    · simpa using congrFun (congrArg Prod.snd hr) ℓ
  have htail : ∀ bu, IsUniformPushforward (tailCore C ch t A₀ bu) := fun bu =>
    isUniformPushforward_pi
      (Ω := fun c : Fin n => Fin d → Fin (S c - 1) → Fin (C.N (C.lay c)) → F)
      (α := fun c => Fin d → Fin (S c - 1) → K × (Fin (ch.mq (C.lay c)) → F)) _
      (fun c => baseSlice_tail_uniform_pi (hev (C.lay c))
        (fun j => sliceOf (C.N (C.lay c)) (S c) (coordPoly C.basis j
          (quot C c (accs C A₀ (masks bu.2)) (cols C t bu.1 c) (masks bu.2)))))
  have h1 := isUniformPushforward_prod _ _ hcol hmask
  have h2 := isUniformPushforward_fiberwise _ _ h1 htail
  exact isUniformPushforward_prod _ _ h2 (isUniformPushforward_id (α := Opn ch × UVec ch))

/-- **Honest-verifier zero knowledge with per-mask point sets.** For an honest witness, a
well-formed batch whose circuits read only the masks `rd` allows, challenges good for every mask
on its own point set and an FRI view map with the roll-in simulation property, the honest view
and the simulator's view have the same distribution. -/
theorem hiding_hvzk_heights_per_mask (hC : HShapeOk C) (hG : HGoodM rd C ch)
    (hon : HHonest C t A₀) (hread : ReadsOnly C rd)
    (hRoll : RollSim V (rollPts ch) (rollDeg C) (maskQuot ch.ζ (ch.xs 0))
      (2 * C.N 0 - (finrank F K + ch.mq 0)))
    (y : HView ch β) :
    unifMass (realView C ch V t A₀) y = unifMass (assembleM rd ch V) y := by
  have : Nonempty (HCoreM rd ch) :=
    ⟨(((fun _ _ => (0, 0, fun _ => 0), fun _ => (fun _ => (0, fun _ => 0), 0)),
      fun _ _ _ => (0, fun _ => 0)), (fun _ => 0, fun _ _ => 0), fun _ => 0)⟩
  rw [real_eq_hyb1M hC hG hon y, hyb1_eq_hyb2M hC hG hon hRoll y,
    hyb2_eq_assembleM hC hG hon hread]
  exact unifMass_comp_eq_of_eq' (F₂ := (id : HCoreM rd ch → HCoreM rd ch))
    (fun z => unifMass_eq_of_isUniformPushforward (coreHyb_uniformM hC hG)
      isUniformPushforward_id z) (assembleM rd ch V) y

/-- **`hiding_hvzk_heights_per_fri` with per-mask point sets.** -/
theorem hiding_hvzk_heights_per_fri_mask (hC : HShapeOk C) (hG : HGoodM rd C ch)
    (hon : HHonest C t A₀) (hread : ReadsOnly C rd)
    {rs : List (ℕ × K)} (hlen : rs.length = R) (hR : 0 < R) (hrs : ∀ p ∈ rs, 0 < p.1)
    (hA : 2 ≤ mrArity rs 0) (c : ℕ → K) (Q : ℕ → Set K) (Pq : ℕ → Finset K)
    (hQP : ∀ j i, j < i → i ≤ R → ∀ y ∈ Q j, y ^ mrSeg rs j i ∈ Pq i)
    (hxQ : ∀ k, algebraMap F K (ch.xs 0 k) ∈ Q 0)
    (hβ : (conjQuot F ch.ζ).eval (mrChal rs 0) ≠ 0)
    (hinj : Set.InjOn (fun ρ => ρ ^ mrArity rs 0) {ρ | ρ ∈ (conjQuot F ch.ζ).roots})
    (hdisj : ∀ ρ ∈ (conjQuot F ch.ζ).roots, ρ ^ mrArity rs 0 ∉ Pq 1)
    (hD : finrank F K + ch.mq 0 + 1 ≤ 2 * C.N 0)
    (hEdeg : mrArity rs 0 * (finrank F K - 1 + (Pq 1).card) + 1 < 2 * C.N 0 - 1)
    (s : Fin R → K) (hPt : ∀ k : Fin R, ∀ y ∈ Pq ((k : ℕ) + 1), s k * y ∈ rollPts ch k)
    (hnW : ∀ k : Fin R, (rollDeg C k - 1) * mrSeg rs 0 ((k : ℕ) + 1) < 2 * C.N 0 - 1)
    (y : HView ch (((j : Fin rs.length) → Q j → K) ×
      ((i : Fin rs.length) → Pq ((i : ℕ) + 1) → K) × K[X])) :
    unifMass (realView C ch (fun G Wf => multiRollView rs c Q Pq (mrRescale s Wf) G) t A₀) y =
      unifMass (assembleM rd ch (fun G Wf => multiRollView rs c Q Pq (mrRescale s Wf) G)) y :=
  hiding_hvzk_heights_per_mask hC hG hon hread
    (multiRoll_rollSim (hG.xs_inj 0) (natDegree_minpoly_of_prime hC.prime hG.ζ_out)
      hC.two_le hlen hR hrs hA c Q Pq hQP hxQ hβ hinj hdisj hD hEdeg s (rollPts ch)
      (rollDeg C) hPt hnW) y

end Main

end Cryptix.CertiFRI.Zk.HidingHeightsPerMask
