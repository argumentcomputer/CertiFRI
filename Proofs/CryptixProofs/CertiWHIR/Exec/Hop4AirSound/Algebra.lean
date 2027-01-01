import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.Framing
import CryptixProofs.CertiWHIR.Theory.Sumcheck

/-!
# Explicitly Quantified Sumcheck, `4`-Ary GKR, & Schwartz-Zippel Bounds (`Fp5Model`)
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound
open scoped BigOperators

/-! ## 2. Explicitly Quantified Sumcheck, `4`-Ary GKR, & Schwartz-Zippel Bounds (`Fp5Model`) -/

/-- Exact `RbrSound` bound for any `Hop 4` GKR sumcheck layer (`deg = 3` binary or `deg = 5` `4`-ary):
each round fails with probability `≤ deg / p^5` over `Fp5Model`. -/
theorem hop4_gkr_layer_rbr_sound {deg l : Nat}
    {trueSum : List Fp5Model → Fp5Model} {honest : List Fp5Model → Fp5Model[X]}
    (spec : SumcheckSpec deg trueSum honest) (σ₀ : Fp5Model) :
    RbrSound l (sumcheckDoomed deg σ₀ trueSum)
      (fun _ => (deg : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  have h := air_sumcheck_rbr_sound (F := Fp5Model) (d := deg) (m := l) spec σ₀
  simpa [Fp5Model.card_fp5Model] using h

/-- Exact `RbrSound` bound for the `(m - 2)`-round degree-5 outer `4`-row banked AIR sumcheck
(`≤ 5 / p^5` per round over `Fp5Model`). -/
theorem hop4_outer_air_rbr_sound {mHi : Nat}
    {trueSum : List Fp5Model → Fp5Model} {honest : List Fp5Model → Fp5Model[X]}
    (spec : SumcheckSpec 5 trueSum honest) (σ₀ : Fp5Model) :
    RbrSound mHi (sumcheckDoomed 5 σ₀ trueSum)
      (fun _ => (5 : ℝ) / (Goldilocks.order : ℝ) ^ 5) :=
  hop4_gkr_layer_rbr_sound spec σ₀

/-- Exact `RbrSound` bound for the `m`-round degree-2 shift-batching sumcheck
(`≤ 2 / p^5` per round over `Fp5Model`). -/
theorem hop4_shift_batch_rbr_sound {m : Nat}
    {trueSum : List Fp5Model → Fp5Model} {honest : List Fp5Model → Fp5Model[X]}
    (spec : SumcheckSpec 2 trueSum honest) (σ₀ : Fp5Model) :
    RbrSound m (sumcheckDoomed 2 σ₀ trueSum)
      (fun _ => (2 : ℝ) / (Goldilocks.order : ℝ) ^ 5) :=
  hop4_gkr_layer_rbr_sound spec σ₀

/-- **Schwartz-Zippel Soundness of `zeta`-Folded AIR Constraint Batching (`foldResiduals`):**
Evaluating `foldResiduals zeta res` equals `(resPoly res).eval zeta`; if ANY residual in `res`
is non-zero, then `foldResiduals zeta res = 0` holds for a fraction `≤ res.length / p^5` of
challenges `zeta ∈ Fp5Model`! -/
noncomputable def residualsPoly : List Fp5Model → Fp5Model[X]
  | [] => 0
  | r :: rs => C r + X * residualsPoly rs

theorem natDegree_residualsPoly_le (rs : List Fp5Model) :
    (residualsPoly rs).natDegree ≤ rs.length := by
  induction rs with
  | nil => simp [residualsPoly]
  | cons r rs ih =>
    unfold residualsPoly
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · refine (natDegree_mul_le (p := X) (q := residualsPoly rs)).trans ?_
      have hx : (X : Fp5Model[X]).natDegree ≤ 1 := natDegree_X_le
      simp only [List.length_cons]
      omega

theorem residualsPoly_ne_zero_of_exists {rs : List Fp5Model} (h : ∃ r ∈ rs, r ≠ 0) :
    residualsPoly rs ≠ 0 := by
  induction rs with
  | nil => rcases h with ⟨_, hmem, _⟩; simp at hmem
  | cons r rs ih =>
    intro h0
    have hcoeff0 := congrArg (fun p => p.eval 0) h0
    simp only [residualsPoly, eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero,
      eval_zero] at hcoeff0
    rcases h with ⟨x, hx, hne⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact hne hcoeff0
    · have hX : X * residualsPoly rs = 0 := by
        simpa [residualsPoly, hcoeff0] using h0
      exact ih ⟨x, hmem, hne⟩ (mul_left_cancel₀ X_ne_zero (by simpa using hX))

private theorem ring_fold_step {R : Type} [CommRing R] (acc zPow r ζ e : R) :
    acc + zPow * r + zPow * ζ * e = acc + zPow * (r + ζ * e) := by ring

theorem foldResiduals_toModel_eq_eval (zeta : GoldilocksExt5) (rs : List GoldilocksExt5) :
    GoldilocksExt5.toModel (foldResiduals zeta rs) =
      (residualsPoly (rs.map GoldilocksExt5.toModel)).eval (GoldilocksExt5.toModel zeta) := by
  have hgo : ∀ (xs : List GoldilocksExt5) (acc zPow : GoldilocksExt5),
      GoldilocksExt5.toModel (foldResidualsGo zeta xs acc zPow) =
        GoldilocksExt5.toModel acc +
          GoldilocksExt5.toModel zPow *
            (residualsPoly (xs.map GoldilocksExt5.toModel)).eval (GoldilocksExt5.toModel zeta) := by
    intro xs
    induction xs with
    | nil =>
      intro acc zPow
      rw [foldResidualsGo, List.map_nil, residualsPoly, eval_zero, mul_zero, add_zero]
    | cons r rest ih =>
      intro acc zPow
      rw [foldResidualsGo, ih, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul,
        GoldilocksExt5.toModel_mul, List.map_cons, residualsPoly, eval_add, eval_C, eval_mul, eval_X]
      exact ring_fold_step _ _ _ _ _
  rw [foldResiduals, hgo, GoldilocksExt5.toModel_zero, GoldilocksExt5.toModel_one, zero_add, one_mul]

/-- Explicit `FractionLE` Schwartz-Zippel bound for `foldResiduals`: if any residual in `rs` is
non-zero, `foldResiduals zeta rs = 0` on at most `rs.length / p^5` of `zeta ∈ Fp5Model`. -/
theorem foldResiduals_schwartz_zippel {rs : List Fp5Model} (h : ∃ r ∈ rs, r ≠ 0) :
    FractionLE (fun ζ : Fp5Model => (residualsPoly rs).eval ζ = 0)
      ((rs.length : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  have hne := residualsPoly_ne_zero_of_exists h
  have hfb := fractionLE_eval_eq_zero hne
  refine hfb.mono_right ?_
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model]; push_cast; rfl
  rw [hcard]
  have hdeg : ((residualsPoly rs).natDegree : ℝ) ≤ (rs.length : ℝ) := by
    exact_mod_cast natDegree_residualsPoly_le rs
  have hpos : (0 : ℝ) ≤ (Goldilocks.order : ℝ) ^ 5 := by positivity
  gcongr

/-- **`4`-Ary GKR Public-Boundary Soundness (`v_num_0 = pub_rat * v_den_0`):**
In any `4`-ary GKR rational-addition tree `T` whose root satisfies `num_0 = pubRat * den_0`
with `den_0 ≠ 0`, every leaf denominator is non-zero AND the sum of leaf fractions minus
`pubRat` equals EXACTLY `0` (ready to invoke `gkr_logup_schwartz_zippel_sound`!). -/
theorem hop4_gkr_pub_rat_sound {L : Nat} (T : Gkr4AryTree Fp5Model L) (pubRat : Fp5Model)
    (hden : T.den ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩ ≠ 0)
    (hroot : T.num ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩ =
      pubRat * T.den ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩) :
    (∀ j : Fin (4 ^ L), T.den (Fin.last L) j ≠ 0) ∧
    (∑ j : Fin (4 ^ L), T.num (Fin.last L) j / T.den (Fin.last L) j) - pubRat = 0 := by
  obtain ⟨hleaves, hsum⟩ := gkr4_tree_rational_sum T hden
  refine ⟨hleaves, ?_⟩
  rw [← hsum, hroot, mul_div_cancel_right₀ pubRat hden, sub_self]

/-- **Exact Public-Statement Recovery from `TAG_PUB_IO` LogUp Bus Balance:**
Suppose a `TAG_PUB_IO` bus multiset consists of `+1` trace emissions for witnessed digests
`(wInnerVk, wClaim, wHop3Vk)` and `-1` verifier boundary entries for public digests
`(innerVk, claim, hop3Vk)` (each encoded as 4 `u32`-limb tuples under `tagPubIo = 9`).
Whenever `Model.Balanced` holds on this bus, the witnessed digests equal the EXACT public digests:
`wInnerVk = innerVk ∧ wClaim = claim ∧ wHop3Vk = hop3Vk`! -/
theorem hop4_pub_io_balance_implies_exact_digests
    (wInnerVk wClaim wHop3Vk innerVk claim hop3Vk : Digest64)
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced
      (((hop4PubIoTuples wInnerVk wClaim wHop3Vk).toList.map fun t =>
          ((1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) ++
       ((hop4PubIoTuples innerVk claim hop3Vk).toList.map fun t =>
          ((-1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)))) :
    wInnerVk = innerVk ∧ wClaim = claim ∧ wHop3Vk = hop3Vk := by
  let enc (d : Digest64) (base : Nat) : List (List Fp5Model) :=
    (digest64PubIoTuples base d).toList.map fun t =>
      (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel
  let wAll : List (List Fp5Model) :=
    enc wInnerVk 0 ++ enc wClaim 4 ++ enc wHop3Vk 8
  let pAll : List (List Fp5Model) :=
    enc innerVk 0 ++ enc claim 4 ++ enc hop3Vk 8
  have hwAll_eq : ((hop4PubIoTuples wInnerVk wClaim wHop3Vk).toList.map fun t =>
      ((1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) =
      wAll.map (fun u => (1, u)) := by
    simp [wAll, enc, hop4PubIoTuples, List.map_append, List.map_map, Function.comp_def]
  have hpAll_eq : ((hop4PubIoTuples innerVk claim hop3Vk).toList.map fun t =>
      ((-1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) =
      pAll.map (fun u => (-1, u)) := by
    simp [pAll, enc, hop4PubIoTuples, List.map_append, List.map_map, Function.comp_def]
  rw [hwAll_eq, hpAll_eq] at hbal
  -- Helper: any element `u ∈ wAll` must also appear in `pAll` (otherwise its positive count `∈ [1, 12]`
  -- cannot sum to `0` in `Fp5Model`!)
  have hmem_p : ∀ u ∈ wAll, u ∈ pAll := by
    intro u hu
    by_contra hnot
    have hnot_fp : ∀ v ∈ pAll, fpPoly v ≠ fpPoly u := by
      intro v hv heq
      have hlen_w : ∀ x ∈ wAll, x.length = 6 := by
        intro x hx
        simp only [wAll, enc, List.mem_append, List.mem_map] at hx
        rcases hx with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
          · simp only [Array.mem_toList_iff, digest64PubIoTuples, Array.mem_ofFn] at ht
            rcases ht with ⟨k, rfl⟩
            rfl
      have hlen_p : ∀ x ∈ pAll, x.length = 6 := by
        intro x hx
        simp only [pAll, enc, List.mem_append, List.mem_map] at hx
        rcases hx with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
          · simp only [Array.mem_toList_iff, digest64PubIoTuples, Array.mem_ofFn] at ht
            rcases ht with ⟨k, rfl⟩
            rfl
      have hvu : v = u := (fpPoly_eq_iff_of_length_eq ((hlen_p v hv).trans (hlen_w u hu).symm)).mp heq
      exact hnot (hvu ▸ hv)
    have hsupp : ∀ it ∈ (wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))),
        fpPoly it.2 = fpPoly u → it.1 = 1 ∨ u ∈ ({x | x ∈ pAll} : Set (List Fp5Model)) := by
      intro it hit hfp
      rcases List.mem_append.mp hit with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, _, rfl⟩
        exact Or.inl rfl
      · rcases List.mem_map.mp h2 with ⟨v, hv, rfl⟩
        exact absurd hfp (hnot_fp v hv)
    have hpos : 0 < ((wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).filter
        fun it => decide (fpPoly it.2 = fpPoly u)).length := by
      rw [List.length_pos_iff_exists_mem]
      refine ⟨(1, u), List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩),
        by simp⟩⟩
    have hlen_all : (wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).length = 24 := by
      simp [wAll, pAll, enc, digest64PubIoTuples]
    have hlt : ((wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).filter
        fun it => decide (fpPoly it.2 = fpPoly u)).length < Goldilocks.order := by
      have h1 := List.length_filter_le (fun it : Fp5Model × List Fp5Model =>
        decide (fpPoly it.2 = fpPoly u))
        (wAll.map (fun x => ((1 : Fp5Model), x)) ++ pAll.map (fun x => ((-1 : Fp5Model), x)))
      have hp : 24 < Goldilocks.order := by unfold Goldilocks.order; omega
      omega
    exact hnot (balanced_mem_of_positive_query hbal hsupp hpos hlt)
  -- Since the 12 `io_idx` values `0..11` are pairwise distinct in `Fp5Model`, each slot `i ∈ 0..11`
  -- in `wAll` must match the EXACT corresponding slot `i` in `pAll`!
  have hio_inj : ∀ a b : Nat, a < 12 → b < 12 →
      GoldilocksExt5.toModel (ext5OfNat a) = GoldilocksExt5.toModel (ext5OfNat b) → a = b := by
    intro a b ha hb hab
    rw [toModel_ext5OfNat, toModel_ext5OfNat] at hab
    have hc0 : (a : GoldilocksField) = (b : GoldilocksField) := by
      have h1 : (a : Fp5Model) = Fp5Model.embed (a : GoldilocksField) :=
        (map_natCast Fp5Model.embedHom a).symm
      have h2 : (b : Fp5Model) = Fp5Model.embed (b : GoldilocksField) :=
        (map_natCast Fp5Model.embedHom b).symm
      rw [h1, h2] at hab
      exact congrArg Fp5Model.c0 hab
    have hp : 12 < Goldilocks.order := by unfold Goldilocks.order; omega
    have hv := congrArg ZMod.val hc0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have hmatch_block : ∀ (base : Nat) (wd pd : Digest64), base + 4 ≤ 12 →
      (∀ k : Fin 4,
        ((tagPubIo : Fp5Model) ::
          ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∈ pAll) →
      (∀ v ∈ pAll, ∀ k : Fin 4,
        v = ((tagPubIo : Fp5Model) ::
          ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
        ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel =
        ((digest64PubIoTuples base pd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
      wd = pd := by
    intro base wd pd _ hmem hall
    apply digest64PubIoTuples_toModel_injective base wd pd
    apply Array.ext
    · simp [digest64PubIoTuples]
    · intro i hi1 _
      have hi : i < 4 := by simpa [digest64PubIoTuples] using hi1
      simp only [Array.getElem_map]
      exact hall _ (hmem ⟨i, hi⟩) ⟨i, hi⟩ rfl
  have hpAll_slot : ∀ v ∈ pAll,
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 0 innerVk)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∨
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 4 claim)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∨
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 8 hop3Vk)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) := by
    intro v hv
    simp only [pAll, enc, List.mem_append, List.mem_map] at hv
    rcases hv with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · left
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      have hi4 : i < 4 := by simpa [digest64PubIoTuples] using hi
      exact ⟨⟨i, hi4⟩, rfl⟩
    · right; left
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      have hi4 : i < 4 := by simpa [digest64PubIoTuples] using hi
      exact ⟨⟨i, hi4⟩, rfl⟩
    · right; right
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      have hi4 : i < 4 := by simpa [digest64PubIoTuples] using hi
      exact ⟨⟨i, hi4⟩, rfl⟩
  have hidx_eq : ∀ {b1 b2 : Nat} {d1 d2 : Digest64} {k1 k2 : Fin 4},
      b1 + k1.val < 12 → b2 + k2.val < 12 →
      ((tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples b1 d1)[k1.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) =
      ((tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples b2 d2)[k2.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
      b1 + k1.val = b2 + k2.val := by
    intro b1 b2 d1 d2 k1 k2 h1 h2 heq
    have hhd := congrArg (fun l => l.getD 1 0) heq
    simp only [digest64PubIoTuples, Array.getElem_ofFn, List.map_cons,
      List.getD_cons_succ, List.getD_cons_zero] at hhd
    exact hio_inj _ _ h1 h2 hhd
  refine ⟨?_, ?_, ?_⟩
  · refine hmatch_block 0 wInnerVk innerVk (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 0 wInnerVk)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
  · refine hmatch_block 4 wClaim claim (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 4 wClaim)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm
      · have := hidx_eq (by omega) (by omega) heq; omega
  · refine hmatch_block 8 wHop3Vk hop3Vk (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_right _ ?_
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 8 wHop3Vk)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm

/-- **Exact Public-Statement Recovery for Bridged `Hop 4b` (`viaM24Bridge = true`, `io_idx = 0..15`,
Helium QC P2-4):**
Whenever `Model.Balanced` holds on the `16`-tuple `TAG_PUB_IO` bus (`+1` witnessed digests
`(wInnerVk, wClaim, wHop3Vk, wHop4aVk)` vs `-1` verifier boundary digests
`(innerVk, claim, hop3Vk, hop4aVk)` across `io_idx = 0..15`), ALL FOUR 64-byte digests match
identically! -/
theorem hop4_bridged_pub_io_balance_implies_exact_digests
    (wInnerVk wClaim wHop3Vk wHop4aVk innerVk claim hop3Vk hop4aVk : Digest64)
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced
      ((((hop4PubIoTuples wInnerVk wClaim wHop3Vk ++ digest64PubIoTuples 12 wHop4aVk).toList.map fun t =>
          ((1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) ++
       ((hop4PubIoTuples innerVk claim hop3Vk ++ digest64PubIoTuples 12 hop4aVk).toList.map fun t =>
          ((-1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel))))) :
    wInnerVk = innerVk ∧ wClaim = claim ∧ wHop3Vk = hop3Vk ∧ wHop4aVk = hop4aVk := by
  let enc (d : Digest64) (base : Nat) : List (List Fp5Model) :=
    (digest64PubIoTuples base d).toList.map fun t =>
      (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel
  let wAll : List (List Fp5Model) :=
    enc wInnerVk 0 ++ enc wClaim 4 ++ enc wHop3Vk 8 ++ enc wHop4aVk 12
  let pAll : List (List Fp5Model) :=
    enc innerVk 0 ++ enc claim 4 ++ enc hop3Vk 8 ++ enc hop4aVk 12
  have hwAll_eq : ((hop4PubIoTuples wInnerVk wClaim wHop3Vk ++ digest64PubIoTuples 12 wHop4aVk).toList.map fun t =>
      ((1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) =
      wAll.map (fun u => (1, u)) := by
    simp [wAll, enc, hop4PubIoTuples, List.map_append, List.map_map, Function.comp_def]
  have hpAll_eq : ((hop4PubIoTuples innerVk claim hop3Vk ++ digest64PubIoTuples 12 hop4aVk).toList.map fun t =>
      ((-1 : Fp5Model), (tagPubIo : Fp5Model) :: t.map GoldilocksExt5.toModel)) =
      pAll.map (fun u => (-1, u)) := by
    simp [pAll, enc, hop4PubIoTuples, List.map_append, List.map_map, Function.comp_def]
  rw [hwAll_eq, hpAll_eq] at hbal
  have hmem_p : ∀ u ∈ wAll, u ∈ pAll := by
    intro u hu
    by_contra hnot
    have hnot_fp : ∀ v ∈ pAll, fpPoly v ≠ fpPoly u := by
      intro v hv heq
      have hlen_w : ∀ x ∈ wAll, x.length = 6 := by
        intro x hx
        simp only [wAll, enc, List.mem_append, List.mem_map] at hx
        rcases hx with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
          · simp only [Array.mem_toList_iff, digest64PubIoTuples, Array.mem_ofFn] at ht
            rcases ht with ⟨k, rfl⟩; rfl
      have hlen_p : ∀ x ∈ pAll, x.length = 6 := by
        intro x hx
        simp only [pAll, enc, List.mem_append, List.mem_map] at hx
        rcases hx with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
          · simp only [Array.mem_toList_iff, digest64PubIoTuples, Array.mem_ofFn] at ht
            rcases ht with ⟨k, rfl⟩; rfl
      have hvu : v = u := (fpPoly_eq_iff_of_length_eq ((hlen_p v hv).trans (hlen_w u hu).symm)).mp heq
      exact hnot (hvu ▸ hv)
    have hsupp : ∀ it ∈ (wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))),
        fpPoly it.2 = fpPoly u → it.1 = 1 ∨ u ∈ ({x | x ∈ pAll} : Set (List Fp5Model)) := by
      intro it hit hfp
      rcases List.mem_append.mp hit with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, _, rfl⟩; exact Or.inl rfl
      · rcases List.mem_map.mp h2 with ⟨v, hv, rfl⟩; exact absurd hfp (hnot_fp v hv)
    have hpos : 0 < ((wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).filter
        fun it => decide (fpPoly it.2 = fpPoly u)).length := by
      rw [List.length_pos_iff_exists_mem]
      refine ⟨(1, u), List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩),
        by simp⟩⟩
    have hlen_all : (wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).length = 32 := by
      simp [wAll, pAll, enc, digest64PubIoTuples]
    have hlt : ((wAll.map (fun x => ((1 : Fp5Model), x)) ++
        pAll.map (fun x => ((-1 : Fp5Model), x))).filter
        fun it => decide (fpPoly it.2 = fpPoly u)).length < Goldilocks.order := by
      have h1 := List.length_filter_le (fun it : Fp5Model × List Fp5Model =>
        decide (fpPoly it.2 = fpPoly u))
        (wAll.map (fun x => ((1 : Fp5Model), x)) ++ pAll.map (fun x => ((-1 : Fp5Model), x)))
      have hp : 32 < Goldilocks.order := by unfold Goldilocks.order; omega
      omega
    exact hnot (balanced_mem_of_positive_query hbal hsupp hpos hlt)
  have hio_inj : ∀ a b : Nat, a < 16 → b < 16 →
      GoldilocksExt5.toModel (ext5OfNat a) = GoldilocksExt5.toModel (ext5OfNat b) → a = b := by
    intro a b ha hb hab
    rw [toModel_ext5OfNat, toModel_ext5OfNat] at hab
    have hc0 : (a : GoldilocksField) = (b : GoldilocksField) := by
      have h1 : (a : Fp5Model) = Fp5Model.embed (a : GoldilocksField) :=
        (map_natCast Fp5Model.embedHom a).symm
      have h2 : (b : Fp5Model) = Fp5Model.embed (b : GoldilocksField) :=
        (map_natCast Fp5Model.embedHom b).symm
      rw [h1, h2] at hab
      exact congrArg Fp5Model.c0 hab
    have hp : 16 < Goldilocks.order := by unfold Goldilocks.order; omega
    have hv := congrArg ZMod.val hc0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have hmatch_block : ∀ (base : Nat) (wd pd : Digest64), base + 4 ≤ 16 →
      (∀ k : Fin 4,
        ((tagPubIo : Fp5Model) ::
          ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∈ pAll) →
      (∀ v ∈ pAll, ∀ k : Fin 4,
        v = ((tagPubIo : Fp5Model) ::
          ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
        ((digest64PubIoTuples base wd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel =
        ((digest64PubIoTuples base pd)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
      wd = pd := by
    intro base wd pd _ hmem hall
    apply digest64PubIoTuples_toModel_injective base wd pd
    apply Array.ext
    · simp [digest64PubIoTuples]
    · intro i hi1 _
      have hi : i < 4 := by simpa [digest64PubIoTuples] using hi1
      simp only [Array.getElem_map]
      exact hall _ (hmem ⟨i, hi⟩) ⟨i, hi⟩ rfl
  have hpAll_slot : ∀ v ∈ pAll,
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 0 innerVk)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∨
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 4 claim)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∨
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 8 hop3Vk)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) ∨
      (∃ k : Fin 4, v = (tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples 12 hop4aVk)[k.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) := by
    intro v hv
    simp only [pAll, enc, List.mem_append, List.mem_map] at hv
    rcases hv with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · left
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      exact ⟨⟨i, by simpa [digest64PubIoTuples] using hi⟩, rfl⟩
    · right; left
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      exact ⟨⟨i, by simpa [digest64PubIoTuples] using hi⟩, rfl⟩
    · right; right; left
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      exact ⟨⟨i, by simpa [digest64PubIoTuples] using hi⟩, rfl⟩
    · right; right; right
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ht) with ⟨i, hi, rfl⟩
      exact ⟨⟨i, by simpa [digest64PubIoTuples] using hi⟩, rfl⟩
  have hidx_eq : ∀ {b1 b2 : Nat} {d1 d2 : Digest64} {k1 k2 : Fin 4},
      b1 + k1.val < 16 → b2 + k2.val < 16 →
      ((tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples b1 d1)[k1.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) =
      ((tagPubIo : Fp5Model) ::
        ((digest64PubIoTuples b2 d2)[k2.val]'(by simp [digest64PubIoTuples])).map GoldilocksExt5.toModel) →
      b1 + k1.val = b2 + k2.val := by
    intro b1 b2 d1 d2 k1 k2 h1 h2 heq
    have hhd := congrArg (fun l => l.getD 1 0) heq
    simp only [digest64PubIoTuples, Array.getElem_ofFn, List.map_cons,
      List.getD_cons_succ, List.getD_cons_zero] at hhd
    exact hio_inj _ _ h1 h2 hhd
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hmatch_block 0 wInnerVk innerVk (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 0 wInnerVk)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
  · refine hmatch_block 4 wClaim claim (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 4 wClaim)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
  · refine hmatch_block 8 wHop3Vk hop3Vk (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 8 wHop3Vk)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm
      · have := hidx_eq (by omega) (by omega) heq; omega
  · refine hmatch_block 12 wHop4aVk hop4aVk (by decide) (fun k => hmem_p _ ?_) (fun v hv k heq => ?_)
    · refine List.mem_append_right _ ?_
      exact List.mem_map.mpr ⟨(digest64PubIoTuples 12 wHop4aVk)[k.val]'(by simp [digest64PubIoTuples]),
        Array.mem_toList_iff.mpr (Array.getElem_mem _), rfl⟩
    · rcases hpAll_slot v hv with ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩ | ⟨k', rfl⟩
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have := hidx_eq (by omega) (by omega) heq; omega
      · have hkk := hidx_eq (by omega) (by omega) heq
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq; exact (List.cons.inj heq).2.symm

end Cryptix.CertiWHIR.Exec.Hop4AirSound
