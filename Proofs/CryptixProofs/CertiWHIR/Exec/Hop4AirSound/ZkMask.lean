import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.Algebra

/-!
# Semantic Refinement of `ExtraMaskOpening`, `evalMsbSparseWeight`, & `buildHop4ZkMaskBatch`
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound
open scoped BigOperators

/-! ## 6b. Semantic Refinement of `ExtraMaskOpening`, `evalMsbSparseWeight`, & `buildHop4ZkMaskBatch` (Helium QC P1-5) -/

private theorem range_forIn_eq_list {m : Type → Type} [Monad m] [LawfulMonad m]
    {β : Type} (a b : Nat) (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [a:b] init f = forIn (List.range' a (b - a)) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

private theorem list_forIn_id_yield_eq_foldl {α β : Type} (xs : List α) (init : β)
    (g : α → β → β) :
    (forIn (m := Id) xs init (fun a b => pure (ForInStep.yield (g a b)))).run =
      xs.foldl (fun b a => g a b) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a tl ih => simp [List.foldl_cons]

private theorem option_forIn_range'_yield_eq_foldl {β : Type} (a b : Nat) (init : β)
    (f : Nat → β → β) :
    forIn (m := Option) [a:b] init (fun i acc => pure (ForInStep.yield (f i acc))) =
      some ((List.range' a (b - a)).foldl (fun acc i => f i acc) init) := by
  rw [range_forIn_eq_list]
  induction (List.range' a (b - a)) generalizing init with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.forIn_cons, Option.pure_def, List.foldl_cons]
    exact ih (f x init)

private theorem option_bind_some_do {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

/-- Boolean multilinear equality bit factor `r` (for `true`) or `1 - r` (for `false`) in `Fp5Model`. -/
noncomputable def eqBitModel (r : Fp5Model) (b : Bool) : Fp5Model :=
  if b then r else 1 - r

/-- Exact LSB-first multilinear equality weight `eq(pt, idx) = ∏_{i < pt.size} eqBit(pt[i], idx_i)`
in `Fp5Model`. -/
noncomputable def eqPointBitWeight (pt : Array GoldilocksExt5) (idx : Nat) : Fp5Model :=
  ∏ i : Fin pt.size, eqBitModel (GoldilocksExt5.toModel (pt[i])) (idx.testBit i.val)

private theorem ext5_one_toModel : GoldilocksExt5.toModel GoldilocksExt5.one = 1 :=
  GoldilocksExt5.toModel_one

private theorem ext5_zero_toModel : GoldilocksExt5.toModel GoldilocksExt5.zero = 0 :=
  GoldilocksExt5.toModel_zero

private theorem testBit_add_two_pow {j k i : Nat} (hj : j < 2 ^ k) :
    (j + 2 ^ k).testBit i = if i = k then true else j.testBit i := by
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (j + 2 ^ i) / 2 ^ i = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hj]
    simp [hdiv]
  · simp only [hik, ↓reduceIte]
    by_cases hlt : i < k
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdvd : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (Nat.le_of_lt hlt)
      have hq : 2 ^ k / 2 ^ i = 2 ^ (k - i) := by
        rw [Nat.pow_div (Nat.le_of_lt hlt) (by decide)]
      have hdiv : (j + 2 ^ k) / 2 ^ i = j / 2 ^ i + 2 ^ (k - i) := by
        rw [Nat.add_div_of_dvd_left hdvd, hq]
      have heven : 2 ^ (k - i) % 2 = 0 := by
        have hpos : 1 ≤ k - i := by omega
        have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
          conv_lhs => rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [h2]; omega
      rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
    · have hgt : k + 1 ≤ i := by omega
      have h1 : j + 2 ^ k < 2 ^ i :=
        lt_of_lt_of_le (by rw [Nat.pow_succ]; omega) (Nat.pow_le_pow_right (by decide) hgt)
      have h2 : j < 2 ^ i := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Exact specification of `VerifyZk.ceilLog2`: for any `len ≤ 2 ^ 64`, `len ≤ 2 ^ ceilLog2 len`. -/
theorem ceilLog2_spec (len : Nat) (hlen : len ≤ 2 ^ 64) : len ≤ 2 ^ ceilLog2 len := by
  have hgo : ∀ (fuel bits : Nat), len ≤ 2 ^ (bits + fuel) →
      len ≤ 2 ^ (ceilLog2.go len bits (2 ^ bits) fuel) := by
    intro fuel
    induction fuel with
    | zero =>
      intro bits h; simpa [ceilLog2.go] using h
    | succ fuel ih =>
      intro bits h
      unfold ceilLog2.go
      split_ifs with hge
      · exact hge
      · have h2 : 2 * 2 ^ bits = 2 ^ (bits + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2]
        exact ih (bits + 1) (by rwa [show bits + 1 + fuel = bits + (fuel + 1) by omega])
  unfold ceilLog2
  exact hgo 64 0 (by simpa using hlen)

/-- Exact semantic refinement of `VerifyZk.buildEqTable`:
produces `2 ^ pt.size` entries where entry `idx` refines `eqPointBitWeight pt idx` in `Fp5Model`. -/
theorem buildEqTable_refines (pt : Array GoldilocksExt5) :
    (buildEqTable pt).size = 2 ^ pt.size ∧
    ∀ (idx : Nat) (hidx : idx < (buildEqTable pt).size),
      GoldilocksExt5.toModel ((buildEqTable pt)[idx]'hidx) = eqPointBitWeight pt idx := by
  let innerStep : Array GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 := fun out r =>
    let omr := GoldilocksExt5.one.sub r
    let p := out.toList.foldl (fun (acc : Array GoldilocksExt5 × Array GoldilocksExt5) v =>
      (acc.1.push (v.mul omr), acc.2.push (v.mul r)))
      (Array.mkEmpty out.size, Array.mkEmpty out.size)
    p.1 ++ p.2
  have hInner : ∀ (out : Array GoldilocksExt5) (r : GoldilocksExt5),
      (innerStep out r).size = 2 * out.size ∧
      (∀ (j : Nat) (hj : j < out.size) (hj' : j < (innerStep out r).size),
        GoldilocksExt5.toModel ((innerStep out r)[j]'hj') =
          GoldilocksExt5.toModel (out[j]'hj) * (1 - GoldilocksExt5.toModel r)) ∧
      (∀ (j : Nat) (hj : j < out.size) (hj' : out.size + j < (innerStep out r).size),
        GoldilocksExt5.toModel ((innerStep out r)[out.size + j]'hj') =
          GoldilocksExt5.toModel (out[j]'hj) * GoldilocksExt5.toModel r) := by
    intro out r
    let omr := GoldilocksExt5.one.sub r
    have hfold : ∀ (xs : List GoldilocksExt5) (lo hi : Array GoldilocksExt5),
        let res := xs.foldl (fun (acc : Array GoldilocksExt5 × Array GoldilocksExt5) v =>
          (acc.1.push (v.mul omr), acc.2.push (v.mul r))) (lo, hi)
        res.1 = lo ++ (xs.map fun v => v.mul omr).toArray ∧
        res.2 = hi ++ (xs.map fun v => v.mul r).toArray := by
      intro xs
      induction xs with
      | nil => intro lo hi; simp
      | cons v tl ih =>
        intro lo hi
        dsimp only
        rw [List.foldl_cons]
        have ⟨h1, h2⟩ := ih (lo.push (v.mul omr)) (hi.push (v.mul r))
        refine ⟨?_, ?_⟩
        · rw [h1]; apply Array.toList_inj.mp; simp
        · rw [h2]; apply Array.toList_inj.mp; simp
    have ⟨hlo, hhi⟩ := hfold out.toList (Array.mkEmpty out.size) (Array.mkEmpty out.size)
    have hlo' : (out.toList.foldl (fun (acc : Array GoldilocksExt5 × Array GoldilocksExt5) v =>
        (acc.1.push (v.mul omr), acc.2.push (v.mul r)))
        (Array.mkEmpty out.size, Array.mkEmpty out.size)).1 =
        (out.toList.map fun v => v.mul omr).toArray := by
      simpa using hlo
    have hhi' : (out.toList.foldl (fun (acc : Array GoldilocksExt5 × Array GoldilocksExt5) v =>
        (acc.1.push (v.mul omr), acc.2.push (v.mul r)))
        (Array.mkEmpty out.size, Array.mkEmpty out.size)).2 =
        (out.toList.map fun v => v.mul r).toArray := by
      simpa using hhi
    have hstepEq : innerStep out r =
        (out.toList.map fun v => v.mul omr).toArray ++ (out.toList.map fun v => v.mul r).toArray := by
      dsimp only [innerStep]; rw [hlo', hhi']
    have hsz : (innerStep out r).size = 2 * out.size := by
      rw [hstepEq, Array.size_append]; simp; omega
    refine ⟨hsz, ?_, ?_⟩
    · intro j hj hj'
      have hget : (innerStep out r)[j]'hj' = (out[j]'hj).mul omr := by
        generalize hA : innerStep out r = arr at hj' ⊢
        have hEq : arr = (out.toList.map fun v => v.mul omr).toArray ++
            (out.toList.map fun v => v.mul r).toArray := hA.symm.trans hstepEq
        subst hEq
        have hjlo : j < (out.toList.map fun v => v.mul omr).toArray.size := by simp [hj]
        rw [Array.getElem_append_left hjlo]; simp
      rw [hget]
      change GoldilocksExt5.toModel ((out[j]'hj) * (GoldilocksExt5.one - r)) = _
      rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub, ext5_one_toModel]
    · intro j hj hj'
      have hget : (innerStep out r)[out.size + j]'hj' = (out[j]'hj).mul r := by
        generalize hA : innerStep out r = arr at hj' ⊢
        have hEq : arr = (out.toList.map fun v => v.mul omr).toArray ++
            (out.toList.map fun v => v.mul r).toArray := hA.symm.trans hstepEq
        subst hEq
        have hloSz : (out.toList.map fun v => v.mul omr).toArray.size = out.size := by simp
        rw [Array.getElem_append_right (by omega)]; simp [hloSz]
      rw [hget]
      exact GoldilocksExt5.toModel_mul (out[j]'hj) r
  have hrun : buildEqTable pt = pt.toList.foldl innerStep #[GoldilocksExt5.one] := by
    unfold buildEqTable
    have hstep : ∀ (out : Array GoldilocksExt5) (r : GoldilocksExt5),
        (forIn (m := Id) out (Array.mkEmpty out.size, Array.mkEmpty out.size)
          (fun v (s : Array GoldilocksExt5 × Array GoldilocksExt5) =>
            pure (ForInStep.yield (s.1.push (v.mul (GoldilocksExt5.one.sub r)),
              s.2.push (v.mul r))))).run =
        out.toList.foldl (fun (acc : Array GoldilocksExt5 × Array GoldilocksExt5) v =>
          (acc.1.push (v.mul (GoldilocksExt5.one.sub r)), acc.2.push (v.mul r)))
          (Array.mkEmpty out.size, Array.mkEmpty out.size) := by
      intro out r
      rw [← Array.forIn_toList]
      exact list_forIn_id_yield_eq_foldl out.toList
        (Array.mkEmpty out.size, Array.mkEmpty out.size)
        (fun v (acc : Array GoldilocksExt5 × Array GoldilocksExt5) =>
          (acc.1.push (v.mul (GoldilocksExt5.one.sub r)), acc.2.push (v.mul r)))
    change (forIn (m := Id) pt #[GoldilocksExt5.one] (fun r out => do
      let p ← forIn (m := Id) out (Array.mkEmpty out.size, Array.mkEmpty out.size)
        (fun v (s : Array GoldilocksExt5 × Array GoldilocksExt5) =>
          pure (ForInStep.yield (s.1.push (v.mul (GoldilocksExt5.one.sub r)),
            s.2.push (v.mul r))))
      pure (ForInStep.yield (p.1 ++ p.2)))).run = _
    rw [← Array.forIn_toList]
    have heq : ∀ (xs : List GoldilocksExt5) (init : Array GoldilocksExt5),
        (forIn (m := Id) xs init (fun r out => do
          let p ← forIn (m := Id) out (Array.mkEmpty out.size, Array.mkEmpty out.size)
            (fun v (s : Array GoldilocksExt5 × Array GoldilocksExt5) =>
              pure (ForInStep.yield (s.1.push (v.mul (GoldilocksExt5.one.sub r)),
                s.2.push (v.mul r))))
          pure (ForInStep.yield (p.1 ++ p.2)))).run =
        xs.foldl innerStep init := by
      intro xs
      induction xs with
      | nil => intro init; rfl
      | cons r tl ih =>
        intro init
        simp only [List.forIn_cons, List.foldl_cons, Id.run_bind]
        have hp := hstep init r
        change (forIn (m := Id) tl
          ((forIn (m := Id) init (Array.mkEmpty init.size, Array.mkEmpty init.size)
            (fun v (s : Array GoldilocksExt5 × Array GoldilocksExt5) =>
              pure (ForInStep.yield (s.1.push (v.mul (GoldilocksExt5.one.sub r)),
                s.2.push (v.mul r))))).run.1 ++
           (forIn (m := Id) init (Array.mkEmpty init.size, Array.mkEmpty init.size)
            (fun v (s : Array GoldilocksExt5 × Array GoldilocksExt5) =>
              pure (ForInStep.yield (s.1.push (v.mul (GoldilocksExt5.one.sub r)),
                s.2.push (v.mul r))))).run.2) _).run = _
        rw [hp]
        exact ih (innerStep init r)
    exact heq pt.toList #[GoldilocksExt5.one]
  -- Induct on remaining `xs : List GoldilocksExt5` tracking already-processed prefix `pre`
  have hind : ∀ (xs pre : List GoldilocksExt5) (out : Array GoldilocksExt5),
      out.size = 2 ^ pre.length →
      (∀ (idx : Nat) (hidx : idx < out.size),
        GoldilocksExt5.toModel (out[idx]'hidx) =
          ∏ i : Fin pre.length, eqBitModel (GoldilocksExt5.toModel (pre[i])) (idx.testBit i.val)) →
      let res := xs.foldl innerStep out
      res.size = 2 ^ (pre ++ xs).length ∧
      ∀ (idx : Nat) (hidx : idx < res.size),
        GoldilocksExt5.toModel (res[idx]'hidx) =
          ∏ i : Fin (pre ++ xs).length,
            eqBitModel (GoldilocksExt5.toModel ((pre ++ xs)[i])) (idx.testBit i.val) := by
    intro xs
    induction xs with
    | nil =>
      intro pre out hsz hval
      dsimp only
      rw [List.foldl_nil]
      refine ⟨by simpa using hsz, fun idx hidx => ?_⟩
      rw [hval idx hidx]
      exact Fintype.prod_equiv (finCongr (by simp)) _ _ (fun i => by simp)
    | cons r tl ih =>
      intro pre out hsz hval
      dsimp only
      rw [List.foldl_cons]
      have ⟨hsz1, hlo1, hhi1⟩ := hInner out r
      have hsz' : (innerStep out r).size = 2 ^ (pre ++ [r]).length := by
        rw [hsz1, hsz, List.length_append, List.length_singleton, Nat.pow_succ, Nat.mul_comm]
      have hval' : ∀ (idx : Nat) (hidx : idx < (innerStep out r).size),
          GoldilocksExt5.toModel ((innerStep out r)[idx]'hidx) =
            ∏ i : Fin (pre ++ [r]).length,
              eqBitModel (GoldilocksExt5.toModel ((pre ++ [r])[i])) (idx.testBit i.val) := by
        intro idx hidx
        have hlen : (pre ++ [r]).length = pre.length + 1 := by simp
        have hprodSplit :
            (∏ i : Fin (pre ++ [r]).length,
              eqBitModel (GoldilocksExt5.toModel ((pre ++ [r])[i])) (idx.testBit i.val)) =
            (∏ i : Fin pre.length,
              eqBitModel (GoldilocksExt5.toModel (pre[i])) (idx.testBit i.val)) *
            eqBitModel (GoldilocksExt5.toModel r) (idx.testBit pre.length) := by
          let e : Fin (pre.length + 1) ≃ Fin (pre ++ [r]).length := finCongr hlen.symm
          rw [← Fintype.prod_equiv e
            (fun i => eqBitModel (GoldilocksExt5.toModel ((pre ++ [r])[e i])) (idx.testBit (e i).val))
            (fun j => eqBitModel (GoldilocksExt5.toModel ((pre ++ [r])[j])) (idx.testBit j.val))
            (fun _ => rfl)]
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            have hlt : i.val < pre.length := i.isLt
            simp [e, List.getElem_append_left hlt]
          · simp [e, List.getElem_append_right (le_refl pre.length)]
        rw [hprodSplit]
        by_cases hlt : idx < out.size
        · have hlo := hlo1 idx hlt hidx
          rw [hlo, hval idx hlt]
          have hbitF : idx.testBit pre.length = false := Nat.testBit_lt_two_pow (hsz ▸ hlt)
          simp [eqBitModel, hbitF]
        · have hge : out.size ≤ idx := Nat.le_of_not_lt hlt
          set j := idx - out.size
          have hj : j < out.size := by omega
          have hidxEq : out.size + j = idx := by omega
          have hhi := hhi1 j hj (by omega)
          have hgetEq : (innerStep out r)[idx]'hidx = (innerStep out r)[out.size + j]'(by omega) := by
            congr 1; exact hidxEq.symm
          rw [hgetEq, hhi, hval j hj]
          have hidxPow : idx = j + 2 ^ pre.length := by omega
          have hjPow : j < 2 ^ pre.length := by omega
          have hbitT : idx.testBit pre.length = true := by
            rw [hidxPow, testBit_add_two_pow hjPow]; simp
          rw [show eqBitModel (GoldilocksExt5.toModel r) (idx.testBit pre.length) =
              GoldilocksExt5.toModel r by simp [eqBitModel, hbitT]]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          have hne : i.val ≠ pre.length := Nat.ne_of_lt i.isLt
          rw [hidxPow, testBit_add_two_pow hjPow]
          simp only [hne, ↓reduceIte]
      have hres := ih (pre ++ [r]) (innerStep out r) hsz' hval'
      refine ⟨by simpa [List.append_assoc] using hres.1, fun idx hidx => ?_⟩
      rw [hres.2 idx hidx]
      exact Fintype.prod_equiv (finCongr (by simp [List.append_assoc])) _ _
        (fun i => by simp [List.append_assoc])
  rw [hrun]
  have ⟨hsz, hval⟩ := hind pt.toList [] #[GoldilocksExt5.one] (by simp) (fun idx hidx => by
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0; exact ext5_one_toModel)
  simp only [List.nil_append, Array.length_toList] at hsz hval
  refine ⟨hsz, fun idx hidx => ?_⟩
  rw [hval idx hidx]
  unfold eqPointBitWeight
  refine Finset.prod_congr rfl fun i _ => rfl

/-- **Exact Semantic Refinement of `VerifyZk.evalMsbSparseWeight` (Helium QC P1-5):**
Whenever `evalMsbSparseWeight msbWeights fullPoint = some res` (with `fullPoint.size ≤ 65`, covering
all `m ≤ 64` including production `m_4 = 23`), `res.toModel` equals the EXACT MSB-half sparse
multilinear extension `∑_{off < msbWeights.size} msbWeights[off] · eq(fullPoint, 2^m + off)`! -/
theorem evalMsbSparseWeight_eq_msb_mle (msbWeights fullPoint : Array GoldilocksExt5)
    (hfp : fullPoint.size ≤ 65) (res : GoldilocksExt5)
    (h : evalMsbSparseWeight msbWeights fullPoint = some res) :
    0 < fullPoint.size ∧
    msbWeights.size ≤ 2 ^ (fullPoint.size - 1) ∧
    GoldilocksExt5.toModel res =
      ∑ off : Fin msbWeights.size,
        GoldilocksExt5.toModel (msbWeights[off]) *
          eqPointBitWeight fullPoint (2 ^ (fullPoint.size - 1) + off.val) := by
  unfold evalMsbSparseWeight at h
  by_cases h0 : (fullPoint.size == 0) = true
  · simp [h0] at h
  have hpos : 0 < fullPoint.size := by
    have : fullPoint.size ≠ 0 := by simpa using h0
    omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at h
  set m := fullPoint.size - 1
  by_cases hgt : msbWeights.size > 2 ^ m
  · simp [hgt] at h
  have hle : msbWeights.size ≤ 2 ^ m := Nat.le_of_not_lt hgt
  rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h
  by_cases hemp : msbWeights.isEmpty = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hemp)] at h
    injection h with hr; subst hr
    have hsz0 : msbWeights.size = 0 := by simpa [Array.isEmpty] using hemp
    refine ⟨hpos, hle, ?_⟩
    rw [ext5_zero_toModel]
    symm
    exact Finset.sum_eq_zero fun off _ => absurd off.isLt (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false hemp)] at h
  set sBits := ceilLog2 msbWeights.size
  by_cases hsgt : sBits > m
  · simp [hsgt] at h
  have hsle : sBits ≤ m := Nat.le_of_not_lt hsgt
  rw [ite_eq_right_of_eq_false _ _ (eq_false hsgt)] at h
  -- Unpack both Option `for` loops via `option_forIn_range'_yield_eq_foldl`
  dsimp only at h
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do] at h
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do] at h
  rw [Nat.sub_zero] at h
  injection h with hr; subst hr
  set eqLo := buildEqTable (fullPoint.extract 0 sBits)
  have hExtSz : (fullPoint.extract 0 sBits).size = sBits := by
    simp [Array.size_extract]; omega
  have ⟨heqLoSz, heqLoVal⟩ := buildEqTable_refines (fullPoint.extract 0 sBits)
  rw [hExtSz] at heqLoSz
  change eqLo.size = 2 ^ sBits at heqLoSz
  have hmsLe2s : msbWeights.size ≤ 2 ^ sBits :=
    ceilLog2_spec msbWeights.size (hle.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  -- 1. Evaluate `hiFactor` fold
  have hHiFold : ∀ (start len : Nat) (init : GoldilocksExt5) (hbd : start + len ≤ m),
      GoldilocksExt5.toModel
        ((List.range' start len).foldl
          (fun acc i => acc.mul (GoldilocksExt5.one.sub fullPoint[i]!)) init) =
      GoldilocksExt5.toModel init *
        ∏ k : Fin len, (1 - GoldilocksExt5.toModel (fullPoint[start + k.val]'(by omega))) := by
    intro start len
    induction len with
    | zero => intro init _; simp
    | succ len ih =>
      intro init hbd
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
      change GoldilocksExt5.toModel (_ * (GoldilocksExt5.one - fullPoint[start + len]!)) = _
      rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub, ext5_one_toModel,
          ih init (by omega), getElem!_pos fullPoint (start + len) (by omega),
          Fin.prod_univ_castSucc, mul_assoc]
      rfl
  -- 2. Evaluate `acc` fold
  have hAccFold : ∀ (len : Nat) (hlen : len ≤ msbWeights.size) (init : GoldilocksExt5),
      GoldilocksExt5.toModel
        ((List.range' 0 len).foldl
          (fun acc off => acc.add (msbWeights[off]!.mul eqLo[off]!)) init) =
      GoldilocksExt5.toModel init +
        ∑ off : Fin len,
          GoldilocksExt5.toModel (msbWeights[off.val]'(by omega)) *
            eqPointBitWeight (fullPoint.extract 0 sBits) off.val := by
    intro len
    induction len with
    | zero => intro _ init; simp
    | succ len ih =>
      intro hlen init
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_add]
      change GoldilocksExt5.toModel (_ + msbWeights[len]! * eqLo[len]!) = _
      rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, ih (by omega) init,
          getElem!_pos msbWeights len (by omega),
          getElem!_pos eqLo len (by omega),
          heqLoVal len (by change len < eqLo.size; omega),
          Fin.sum_univ_castSucc, add_assoc]
      rfl
  -- 3. Pointwise factorization of `eqPointBitWeight fullPoint (2^m + off)`
  have hBitSplit : ∀ (off : Fin msbWeights.size),
      GoldilocksExt5.toModel (fullPoint[m]'(by omega)) *
        (∏ k : Fin (m - sBits), (1 - GoldilocksExt5.toModel (fullPoint[sBits + k.val]'(by omega)))) *
        eqPointBitWeight (fullPoint.extract 0 sBits) off.val =
      eqPointBitWeight fullPoint (2 ^ m + off.val) := by
    intro off
    have hoff2s : off.val < 2 ^ sBits := lt_of_lt_of_le off.isLt hmsLe2s
    have hoff2m : off.val < 2 ^ m := lt_of_lt_of_le off.isLt hle
    have hadd : 2 ^ m + off.val = off.val + 2 ^ m := Nat.add_comm _ _
    have hfullSz : fullPoint.size = m + 1 := by omega
    unfold eqPointBitWeight
    let e0 : Fin (m + 1) ≃ Fin fullPoint.size := finCongr hfullSz.symm
    rw [← Fintype.prod_equiv e0
      (fun i => eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 i])) ((2 ^ m + off.val).testBit (e0 i).val))
      (fun j => eqBitModel (GoldilocksExt5.toModel (fullPoint[j])) ((2 ^ m + off.val).testBit j.val))
      (fun _ => rfl)]
    rw [Fin.prod_univ_castSucc]
    have hTop : eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 (Fin.last m)]))
        ((2 ^ m + off.val).testBit (e0 (Fin.last m)).val) =
        GoldilocksExt5.toModel (fullPoint[m]'(by omega)) := by
      have hbitM : (2 ^ m + off.val).testBit m = true := by
        rw [hadd, testBit_add_two_pow hoff2m]; simp
      simp [e0, eqBitModel, hbitM]
    rw [hTop]
    -- Split `Fin m` into `Fin sBits` + `Fin (m - sBits)`
    have hmSplit : sBits + (m - sBits) = m := by omega
    let e1 : Fin (sBits + (m - sBits)) ≃ Fin m := finCongr hmSplit
    rw [← Fintype.prod_equiv e1
      (fun i => eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 (e1 i).castSucc]))
        ((2 ^ m + off.val).testBit (e0 (e1 i).castSucc).val))
      (fun j => eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 j.castSucc]))
        ((2 ^ m + off.val).testBit (e0 j.castSucc).val))
      (fun _ => rfl)]
    rw [Fin.prod_univ_add]
    have hLoEq :
        (∏ i : Fin sBits,
          eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 (e1 (Fin.castAdd (m - sBits) i)).castSucc]))
            ((2 ^ m + off.val).testBit (e0 (e1 (Fin.castAdd (m - sBits) i)).castSucc).val)) =
        ∏ i : Fin (fullPoint.extract 0 sBits).size,
          eqBitModel (GoldilocksExt5.toModel ((fullPoint.extract 0 sBits)[i])) (off.val.testBit i.val) := by
      let eLo : Fin sBits ≃ Fin (fullPoint.extract 0 sBits).size := finCongr hExtSz.symm
      rw [← Fintype.prod_equiv eLo
        (fun i => eqBitModel (GoldilocksExt5.toModel ((fullPoint.extract 0 sBits)[eLo i])) (off.val.testBit (eLo i).val))
        (fun j => eqBitModel (GoldilocksExt5.toModel ((fullPoint.extract 0 sBits)[j])) (off.val.testBit j.val))
        (fun _ => rfl)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne : i.val ≠ m := by omega
      have hbit : (2 ^ m + off.val).testBit i.val = off.val.testBit i.val := by
        rw [hadd, testBit_add_two_pow hoff2m]; simp only [hne, ↓reduceIte]
      have hget : (fullPoint.extract 0 sBits)[eLo i] = fullPoint[i.val]'(by omega) := by
        change (fullPoint.extract 0 sBits)[i.val]'(hExtSz.symm ▸ i.isLt) = fullPoint[i.val]'(by omega)
        simp [Array.getElem_extract]
      have hidx1 : (e0 (e1 (Fin.castAdd (m - sBits) i)).castSucc).val = i.val := rfl
      have hidx2 : (eLo i).val = i.val := rfl
      have hget1 : fullPoint[e0 (e1 (Fin.castAdd (m - sBits) i)).castSucc] = fullPoint[i.val]'(by omega) := rfl
      rw [hget1, hget, hidx1, hidx2, hbit]
    have hMidEq :
        (∏ k : Fin (m - sBits),
          eqBitModel (GoldilocksExt5.toModel (fullPoint[e0 (e1 (Fin.natAdd sBits k)).castSucc]))
            ((2 ^ m + off.val).testBit (e0 (e1 (Fin.natAdd sBits k)).castSucc).val)) =
        ∏ k : Fin (m - sBits), (1 - GoldilocksExt5.toModel (fullPoint[sBits + k.val]'(by omega))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      have hne : sBits + k.val ≠ m := by omega
      have hltPow : off.val < 2 ^ (sBits + k.val) :=
        lt_of_lt_of_le hoff2s (Nat.pow_le_pow_right (by decide) (Nat.le_add_right sBits k.val))
      have hbit : (2 ^ m + off.val).testBit (sBits + k.val) = false := by
        rw [hadd, testBit_add_two_pow hoff2m]
        simp only [hne, ↓reduceIte, Nat.testBit_lt_two_pow hltPow]
      have hidx1 : (e0 (e1 (Fin.natAdd sBits k)).castSucc).val = sBits + k.val := rfl
      have hget1 : fullPoint[e0 (e1 (Fin.natAdd sBits k)).castSucc] =
          fullPoint[sBits + k.val]'(by omega) := rfl
      rw [hget1, hidx1, hbit]
      rfl
    rw [hLoEq, hMidEq]
    ring
  refine ⟨hpos, hle, ?_⟩
  change GoldilocksExt5.toModel (_ * _) = _
  rw [GoldilocksExt5.toModel_mul, hHiFold sBits (m - sBits) fullPoint[m]! (by omega),
      hAccFold msbWeights.size le_rfl GoldilocksExt5.zero,
      getElem!_pos fullPoint m (by omega), ext5_zero_toModel, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun off _ => ?_
  rw [← hBitSplit off, show msbWeights[off.val]'off.isLt = msbWeights[off] from rfl]
  ring

/-- **Semantic `ExtraMaskOpening` Binding Theorem for `verifyWhirZkWithWeightWith` (Helium QC P1-5):**
Acceptance by `verifyWhirZkWithWeightWith H p evalPoint targets (some em) proof = some (root0, maskTarget)`
NOT ONLY enforces all 7 header/length guards, but ALSO proves:
1. `em.msbCoord`, `em.rDots`, `em.maskEval` are absorbed into the transcript BEFORE squeezing
   `(zookRho, batchGamma, betaMask)`,
2. The verifier runs to `cFin.finish = true` with `fullPoint.size = p.logNumRows + 1`,
3. `eqEval (evalPoint.push em.msbCoord) fullPoint = some eqBase` AND
   `evalMsbSparseWeight em.msbWeights fullPoint = some sparseW` (whose `Fp5Model` value equals
   the exact MSB-half sparse MLE sum via `evalMsbSparseWeight_eq_msb_mle`),
4. `baseW` combines `eqBase + betaMask * sparseW` with the Round-0 OOD weights,
5. `evalGluedWeight fullPoint glued baseW = some termW`, `mleEval residual tail = some resEval`,
   and the final sumcheck equation **`claimFin = termW.mul resEval`** holds! -/
theorem verifyWhirZkWithWeightWith_binds_extraMask (H : WhirHashOracle) (p : WhirParams)
    (evalPoint targets : Array GoldilocksExt5) (em : ExtraMaskOpening) (proof : ByteArray)
    (root0 : Digest64) (maskTarget : GoldilocksExt5)
    (h : Cryptix.CertiWHIR.verifyWhirZkWithWeightWith H p evalPoint targets (some em) proof =
      some (root0, maskTarget)) :
    p.mode = .zk ∧ p.zkSaltBytes = 64 ∧ p.shapeValid = true ∧
    evalPoint.size = p.logNumRows ∧ targets.size = p.numCols ∧
    em.rDots.size = p.numCols ∧ em.msbWeights.size ≤ 2 ^ p.logNumRows ∧
    ∃ (ch3 ch4 ch5 : V7Challenger) (zookRho batchGamma betaMask combRand : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5))
      (fullPoint tail residual : Array GoldilocksExt5)
      (glued : Array GluedClaim)
      (eqBase sparseW termW resEval claimFin : GoldilocksExt5),
      (let ch0 := initWhirChallengerMultiWith H p evalPoint targets
       let ch1 := ch0.observeDigest64 root0
       let chMt := observeTaggedWith H ch1 .whirSumcheck
         (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
       let chEm0 := observeTaggedWith H chMt .whirSumcheck
         (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
       let chEm1 := observeTaggedWith H chEm0 .whirSumcheck
         (em.rDots.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty)
       let chEm2 := observeTaggedWith H chEm1 .whirSumcheck
         (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
       sampleChallengeExt5With H chEm2 = some (ch3, zookRho) ∧
       sampleChallengeExt5With H ch3 = some (ch4, batchGamma) ∧
       sampleChallengeExt5With H ch4 = some (ch5, betaMask)) ∧
      fullPoint.size = p.logNumRows + 1 ∧
      eqEval (evalPoint.push em.msbCoord) fullPoint = some eqBase ∧
      evalMsbSparseWeight em.msbWeights fullPoint = some sparseW ∧
      (let combPows := powersExt5 combRand (baseOods.size + 1)
       let baseW0 := eqBase.add (betaMask.mul sparseW)
       let baseWFin := (List.range' 0 baseOods.size).foldl
         (fun bw i => bw.add (combPows[1 + i]!.mul (univariateWeightEval baseOods[i]!.1 fullPoint)))
         baseW0
       evalGluedWeight fullPoint glued baseWFin = some termW) ∧
      mleEval residual tail = some resEval ∧
      claimFin = termW.mul resEval := by
  unfold Cryptix.CertiWHIR.verifyWhirZkWithWeightWith at h
  by_cases hg : (p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      evalPoint.size != p.logNumRows || targets.size != p.numCols) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at h; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨mode, cur0⟩, _, h⟩
  by_cases hm : (mode != .zk) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at h; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur1, r0⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur2, mt⟩, _, h⟩
  dsimp only at h
  by_cases hem : (em.rDots.size != p.numCols || decide (em.msbWeights.size > 2 ^ p.logNumRows)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hem)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hem)] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨msbC, hmsb, h⟩
  injection hmsb with hmsbEq; subst hmsbEq
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch3, zookRho⟩, hch3, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch4, batchGamma⟩, hch4, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch5, betaMask⟩, hch5, h⟩
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do] at h
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do] at h
  dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur3, ch6, baseOods⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch7, combRand⟩, _, h⟩
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do] at h
  dsimp only at h
  -- Skip straight past the `numRounds` round loop as a single `Option.bind`!
  rcases Option.bind_eq_some_iff.mp h with ⟨stR, _, h⟩
  rcases stR with ⟨claim, cur, t, currentRoot, allFolds, glued, residual⟩
  dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cFin, _tFin, claimFin, tail⟩, _, h⟩
  by_cases hfin : (!cFin.finish) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfin)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hfin)] at h
  by_cases hfpsz : ((allFolds ++ tail).size != (evalPoint.push em.msbCoord).size) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfpsz)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hfpsz)] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨eqBase, heqBase, h⟩
  dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨sparseW, hsparseW, h⟩
  rw [option_forIn_range'_yield_eq_foldl, option_bind_some_do, Nat.sub_zero] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨termW, htermW, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨resEval, hresEval, h⟩
  by_cases hclm : (claimFin != termW.mul resEval) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hclm)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hclm)] at h
  injection h with hpair
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq,
    ne_eq, not_or, Decidable.not_not, not_lt] at hg hem hfpsz hclm
  have hs : p.shapeValid = true := by
    cases hsv : p.shapeValid
    · exact absurd hsv hg.1.1.2
    · rfl
  refine ⟨hg.1.1.1.1, hg.1.1.1.2, hs, hg.1.2, hg.2, hem.1, hem.2,
    ch3, ch4, ch5, zookRho, batchGamma, betaMask, combRand, baseOods, allFolds ++ tail, tail,
    residual, glued, eqBase, sparseW, termW, resEval, claimFin,
    ⟨hch3, hch4, hch5⟩, ?_, heqBase, hsparseW, htermW, hresEval, hclm⟩
  rw [hfpsz, Array.size_push, hg.1.2]

/-- **`betaMask` Schwartz-Zippel Separation (`≤ 1 / p^5 < 2^{-319}`, Helium QC P1-5):**
If the claimed extra-mask functional `extraClaim` disagrees with the true committed MSB-half
evaluation `extraTrue`, then `baseClaim + β * extraClaim = baseTrue + β * extraTrue` holds for at
most `1 / p^5` of challenges `β ∈ Fp5Model`! -/
theorem extraMask_betaMask_schwartz_zippel (baseClaim extraClaim baseTrue extraTrue : Fp5Model)
    (hne : extraClaim ≠ extraTrue) :
    FractionLE (fun β : Fp5Model =>
      baseClaim + β * extraClaim = baseTrue + β * extraTrue)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  let poly : Fp5Model[X] := C (baseClaim - baseTrue) + C (extraClaim - extraTrue) * X
  have hdeg : poly.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_mul_le).trans ?_
    simp
  have hpolyNe : poly ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun p : Fp5Model[X] => p.coeff 1) h0
    simp only [poly, coeff_add, coeff_C, coeff_C_mul, coeff_X, mul_one, zero_add,
      coeff_zero, one_ne_zero, ↓reduceIte] at hc1
    exact hne (sub_eq_zero.mp hc1)
  have hsub : ∀ β : Fp5Model,
      baseClaim + β * extraClaim = baseTrue + β * extraTrue → poly.eval β = 0 := by
    intro β h
    simp only [poly, eval_add, eval_C, eval_mul, eval_X]
    linear_combination h
  have hfb := fractionLE_eval_eq_zero hpolyNe
  refine (hfb.mono_left hsub).mono_right ?_
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model]; push_cast; rfl
  rw [hcard]
  have hdegR : (poly.natDegree : ℝ) ≤ 1 := by exact_mod_cast hdeg
  have hpos : (0 : ℝ) ≤ (Goldilocks.order : ℝ) ^ 5 := by positivity
  gcongr

/-- **`zookRho` Schwartz-Zippel Separation (`≤ 1 / p^5 < 2^{-319}`, Helium QC P1-5):**
Given `batchedRDots + ρ * em.maskEval = batchedWTrue + ρ * gMaskTrue`:
if `em.maskEval ≠ gMaskTrue` (`⟨W, g_ext⟩`), then this equality holds for at most `1 / p^5` of
challenges `ρ ∈ Fp5Model`! -/
theorem extraMask_zookRho_schwartz_zippel (batchedRDots maskEval batchedWTrue gMaskTrue : Fp5Model)
    (hne : maskEval ≠ gMaskTrue) :
    FractionLE (fun ρ : Fp5Model =>
      batchedRDots + ρ * maskEval = batchedWTrue + ρ * gMaskTrue)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) :=
  extraMask_betaMask_schwartz_zippel batchedRDots maskEval batchedWTrue gMaskTrue hne

/-! ### Semantic Refinement of `buildHop4ZkMaskBatch` (`addZookSumWeights`, `addZookEvalWeights`, `addGkrSpillWeights`) -/

/-- Exact `Fp5Model` inner product `∑_{i < ws.size} ws[i].toModel * g i`. -/
noncomputable def maskInner (ws : Array GoldilocksExt5) (g : Nat → Fp5Model) : Fp5Model :=
  ∑ i : Fin ws.size, GoldilocksExt5.toModel (ws[i]) * g i.val

/-- Exact `Fp5Model` evaluation of a degree-`deg` ZOOK sum-of-univariates mask polynomial stored
at `polyOff` in `g`:
`G(pt) = g(polyOff) + ∑_{j < pt.size} ∑_{e < deg} g(polyOff + 1 + deg * j + e) * pt[j]^(e + 1)`. -/
noncomputable def zookMaskEval (g : Nat → Fp5Model) (polyOff deg : Nat) (pt : Array GoldilocksExt5) : Fp5Model :=
  g polyOff +
    ∑ j : Fin pt.size, ∑ e : Fin deg,
      g (polyOff + 1 + deg * j.val + e.val) * (GoldilocksExt5.toModel (pt[j])) ^ (e.val + 1)

/-- Exact closed-form Boolean hypercube sum of a degree-`deg` ZOOK mask polynomial over `numVars`
variables stored at `polyOff` in `g`. -/
noncomputable def zookMaskHypercubeSum (g : Nat → Fp5Model) (polyOff numVars deg : Nat) : Fp5Model :=
  if numVars = 0 then
    g polyOff
  else
    ((2 ^ numVars : Nat) : Fp5Model) * g polyOff +
    ((2 ^ (numVars - 1) : Nat) : Fp5Model) *
      ∑ i : Fin (deg * numVars), g (polyOff + 1 + i.val)

/-- **Exact Hypercube-Sum Equivalence (`zookMaskHypercubeSum_eq_bool_sum`, Helium QC P1-5):**
`zookMaskHypercubeSum g polyOff numVars deg` equals the literal Boolean hypercube sum
`∑ b : Fin numVars → Bool, zookMaskEval g polyOff deg (Array.ofFn fun j => if b j then 1 else 0)`! -/
theorem zookMaskHypercubeSum_eq_bool_sum (g : Nat → Fp5Model) (polyOff numVars deg : Nat) :
    zookMaskHypercubeSum g polyOff numVars deg =
      ∑ b : Fin numVars → Bool,
        zookMaskEval g polyOff deg
          (Array.ofFn fun j : Fin numVars => if b j then GoldilocksExt5.one else GoldilocksExt5.zero) := by
  unfold zookMaskHypercubeSum zookMaskEval
  by_cases h0 : numVars = 0
  · subst h0
    simp
  · simp only [h0, ↓reduceIte]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    -- Swap `∑ b` inside `∑ j ∑ e`
    have hpt : ∀ (b : Fin numVars → Bool) (j : Fin numVars) (e : Fin deg),
        (GoldilocksExt5.toModel
          ((Array.ofFn fun k : Fin numVars => if b k then GoldilocksExt5.one else GoldilocksExt5.zero)[j.val]'(by simp))) ^ (e.val + 1) =
        if b j then (1 : Fp5Model) else 0 := by
      intro b j e
      rw [Array.getElem_ofFn]
      cases b j <;> simp [ext5_zero_toModel, ext5_one_toModel]
    have hsumSwap :
        (∑ b : Fin numVars → Bool,
          ∑ j : Fin (Array.ofFn fun k : Fin numVars =>
            if b k then GoldilocksExt5.one else GoldilocksExt5.zero).size,
          ∑ e : Fin deg,
            g (polyOff + 1 + deg * j.val + e.val) *
              (GoldilocksExt5.toModel ((Array.ofFn fun k : Fin numVars =>
                if b k then GoldilocksExt5.one else GoldilocksExt5.zero)[j])) ^ (e.val + 1)) =
        ∑ j : Fin numVars, ∑ e : Fin deg,
          g (polyOff + 1 + deg * j.val + e.val) *
            ∑ b : Fin numVars → Bool, (if b j then (1 : Fp5Model) else 0) := by
      have hre : ∀ b : Fin numVars → Bool,
          (∑ j : Fin (Array.ofFn fun k : Fin numVars =>
            if b k then GoldilocksExt5.one else GoldilocksExt5.zero).size,
           ∑ e : Fin deg,
            g (polyOff + 1 + deg * j.val + e.val) *
              (GoldilocksExt5.toModel ((Array.ofFn fun k : Fin numVars =>
                if b k then GoldilocksExt5.one else GoldilocksExt5.zero)[j])) ^ (e.val + 1)) =
          ∑ j : Fin numVars, ∑ e : Fin deg,
            g (polyOff + 1 + deg * j.val + e.val) * (if b j then (1 : Fp5Model) else 0) := by
        intro b
        let ef : Fin numVars ≃ Fin (Array.ofFn fun k : Fin numVars =>
            if b k then GoldilocksExt5.one else GoldilocksExt5.zero).size :=
          finCongr (by simp)
        rw [← Fintype.sum_equiv ef
          (fun j => ∑ e : Fin deg, g (polyOff + 1 + deg * (ef j).val + e.val) *
            (GoldilocksExt5.toModel ((Array.ofFn fun k : Fin numVars =>
              if b k then GoldilocksExt5.one else GoldilocksExt5.zero)[ef j])) ^ (e.val + 1))
          _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
        congr 1; exact hpt b j e
      simp_rw [hre]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum]
    -- Count `{b : Fin numVars → Bool | b j = true}` = `2 ^ (numVars - 1)`
    have hhalf : ∀ j : Fin numVars,
        (∑ b : Fin numVars → Bool, (if b j then (1 : Fp5Model) else 0)) =
        ((2 ^ (numVars - 1) : Nat) : Fp5Model) := by
      intro j
      have hcard : (Finset.univ.filter fun b : Fin numVars → Bool => b j = true).card =
          2 ^ (numVars - 1) := by
        have hdisj : Disjoint
            (Finset.univ.filter fun b : Fin numVars → Bool => b j = true)
            (Finset.univ.filter fun b : Fin numVars → Bool => b j = false) := by
          rw [Finset.disjoint_filter]; intro b _ h1 h2; rw [h1] at h2; cases h2
        have hunion :
            (Finset.univ.filter fun b : Fin numVars → Bool => b j = true) ∪
            (Finset.univ.filter fun b : Fin numVars → Bool => b j = false) = Finset.univ := by
          ext b; simp
        have hbij : (Finset.univ.filter fun b : Fin numVars → Bool => b j = true).card =
            (Finset.univ.filter fun b : Fin numVars → Bool => b j = false).card := by
          refine Finset.card_bij (fun b _ => Function.update b j false) ?_ ?_ ?_
          · intro b _; simp
          · intro b1 hb1 b2 hb2 hupd
            have h1 : b1 j = true := (Finset.mem_filter.mp hb1).2
            have h2 : b2 j = true := (Finset.mem_filter.mp hb2).2
            funext k
            by_cases hk : k = j
            · subst hk; exact h1.trans h2.symm
            · have := congrFun hupd k; simpa [Function.update, hk] using this
          · intro b hb
            refine ⟨Function.update b j true, by simp, ?_⟩
            funext k
            by_cases hk : k = j
            · subst hk; simp [(Finset.mem_filter.mp hb).2]
            · simp [Function.update, hk]
        have htot := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, ← hbij, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin] at htot
        have hpow : 2 ^ numVars = 2 * 2 ^ (numVars - 1) := by
          conv_lhs => rw [show numVars = (numVars - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
      rw [← Finset.sum_filter]
      simp [hcard]
    rw [hsumSwap]
    simp_rw [hhalf, ← Finset.sum_mul, mul_comm]
    congr 1
    -- Bijection `Fin numVars × Fin deg ≃ Fin (deg * numVars)` via `(j, e) ↦ deg * j + e`
    rw [← Fintype.sum_prod_type']
    let ePair : Fin numVars × Fin deg ≃ Fin (deg * numVars) :=
      { toFun := fun p => ⟨deg * p.1.val + p.2.val, by
          have h1 := p.1.isLt; have h2 := p.2.isLt
          have hmul : deg * p.1.val + deg ≤ deg * numVars := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left deg h1
          omega⟩
        invFun := fun i =>
          if hdeg : deg = 0 then
            False.elim (Nat.not_lt_zero i.val (by simpa [hdeg] using i.isLt))
          else
            (⟨i.val / deg, Nat.div_lt_of_lt_mul i.isLt⟩,
             ⟨i.val % deg, Nat.mod_lt _ (Nat.pos_of_ne_zero hdeg)⟩)
        left_inv := fun ⟨j, e⟩ => by
          have hdeg : deg ≠ 0 := Nat.ne_of_gt (Nat.pos_of_ne_zero (by intro hz; exact absurd e.isLt (by omega)))
          simp only [hdeg, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff]
          constructor
          · rw [Nat.mul_add_div (Nat.pos_of_ne_zero hdeg), Nat.div_eq_of_lt e.isLt, Nat.add_zero]
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
        right_inv := fun i => by
          have hdeg : deg ≠ 0 := by intro hz; exact Nat.not_lt_zero i.val (by simpa [hz] using i.isLt)
          simp only [hdeg, ↓reduceDIte, Fin.ext_iff]
          exact Nat.div_add_mod i.val deg }
    exact (Fintype.sum_equiv ePair _ (fun i => g (polyOff + 1 + i.val)) (fun p => by
      simp [ePair, Nat.add_assoc])).symm

/-- Core single-slot inner-product update lemma: adding `delta` to `ws[idx]` increases
`maskInner ws g` by `delta.toModel * g idx`. -/
private theorem maskInner_set!_add (ws : Array GoldilocksExt5) (idx : Nat) (delta : GoldilocksExt5)
    (g : Nat → Fp5Model) (hidx : idx < ws.size) :
    (ws.set! idx (ws[idx]!.add delta)).size = ws.size ∧
    maskInner (ws.set! idx (ws[idx]!.add delta)) g =
      maskInner ws g + GoldilocksExt5.toModel delta * g idx := by
  have hsz : (ws.set! idx (ws[idx]!.add delta)).size = ws.size := by
    simp [Array.set!_eq_setIfInBounds]
  refine ⟨hsz, ?_⟩
  unfold maskInner
  let e : Fin ws.size ≃ Fin (ws.set! idx (ws[idx]!.add delta)).size := finCongr hsz.symm
  rw [← Fintype.sum_equiv e
    (fun i => GoldilocksExt5.toModel ((ws.set! idx (ws[idx]!.add delta))[e i]) * g (e i).val)
    (fun j => GoldilocksExt5.toModel ((ws.set! idx (ws[idx]!.add delta))[j]) * g j.val)
    (fun _ => rfl)]
  let k0 : Fin ws.size := ⟨idx, hidx⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
      ← Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin ws.size =>
        GoldilocksExt5.toModel (ws[i]) * g i.val) (Finset.mem_univ k0)]
  have hAt : GoldilocksExt5.toModel ((ws.set! idx (ws[idx]!.add delta))[e k0]) * g (e k0).val =
      GoldilocksExt5.toModel (ws[k0]) * g k0.val + GoldilocksExt5.toModel delta * g idx := by
    have hget : (ws.set! idx (ws[idx]!.add delta))[e k0] = (ws[idx]'hidx).add delta := by
      change (ws.set! idx (ws[idx]!.add delta))[idx]'(hsz.symm ▸ hidx) = (ws[idx]'hidx).add delta
      simp only [Array.set!_eq_setIfInBounds, getElem!_pos ws idx hidx, Array.getElem_setIfInBounds_self]
    rw [hget]
    change GoldilocksExt5.toModel ((ws[idx]'hidx) + delta) * g idx = _
    rw [GoldilocksExt5.toModel_add, add_mul]; rfl
  have hRest :
      (∑ i ∈ Finset.univ.erase k0,
        GoldilocksExt5.toModel ((ws.set! idx (ws[idx]!.add delta))[e i]) * g (e i).val) =
      ∑ i ∈ Finset.univ.erase k0, GoldilocksExt5.toModel (ws[i]) * g i.val := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : idx ≠ i.val := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq.symm)
    have hget : (ws.set! idx (ws[idx]!.add delta))[e i] = ws[i] := by
      change (ws.set! idx (ws[idx]!.add delta))[i.val]'(hsz.symm ▸ i.isLt) = ws[i.val]'i.isLt
      simp only [Array.set!_eq_setIfInBounds]
      exact Array.getElem_setIfInBounds_ne i.isLt hne
    rw [hget]; rfl
  rw [hAt, hRest]; ring

private theorem toModel_dot_add (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a.add b) = GoldilocksExt5.toModel a + GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_add a b

private theorem toModel_dot_sub (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a.sub b) = GoldilocksExt5.toModel a - GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_sub a b

private theorem toModel_dot_mul (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a.mul b) = GoldilocksExt5.toModel a * GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_mul a b

private theorem toModel_dot_neg (a : GoldilocksExt5) :
    GoldilocksExt5.toModel a.neg = -GoldilocksExt5.toModel a :=
  GoldilocksExt5.toModel_neg a

/-- Exact `Fp5Model` inner-product refinement of `addZookSumWeights` (Helium QC P1-5). -/
theorem addZookSumWeights_inner (ws : Array GoldilocksExt5) (polyOff numVars deg : Nat)
    (scale : GoldilocksExt5) (g : Nat → Fp5Model)
    (hbd : polyOff + deg * numVars < ws.size) :
    (addZookSumWeights ws polyOff numVars deg scale).size = ws.size ∧
    maskInner (addZookSumWeights ws polyOff numVars deg scale) g =
      maskInner ws g + GoldilocksExt5.toModel scale * zookMaskHypercubeSum g polyOff numVars deg := by
  unfold addZookSumWeights zookMaskHypercubeSum
  by_cases h0 : numVars = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    exact maskInner_set!_add ws polyOff scale g (by omega)
  · have hbeq : (numVars == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, h0, ↓reduceIte]
    let ws0 := ws.set! polyOff (ws[polyOff]!.add (scale.mul (ext5OfNat (2 ^ numVars))))
    let s1 := scale.mul (ext5OfNat (2 ^ (numVars - 1)))
    have ⟨hsz0, hin0⟩ := maskInner_set!_add ws polyOff (scale.mul (ext5OfNat (2 ^ numVars))) g (by omega)
    have hrun : (Id.run do
        let twoM := ext5OfNat (2 ^ numVars)
        let twoM1 := ext5OfNat (2 ^ (numVars - 1))
        let mut ws1 := ws.set! polyOff (ws[polyOff]!.add (scale.mul twoM))
        let s1' := scale.mul twoM1
        let count := deg * numVars
        for i in [1:count + 1] do
          ws1 := ws1.set! (polyOff + i) (ws1[polyOff + i]!.add s1')
        return ws1) =
        (List.range' 1 (deg * numVars)).foldl
          (fun acc i => acc.set! (polyOff + i) (acc[polyOff + i]!.add s1)) ws0 := by
      change (forIn (m := Id) [1:deg * numVars + 1] ws0
        (fun i acc => pure (ForInStep.yield (acc.set! (polyOff + i) (acc[polyOff + i]!.add s1))))).run = _
      rw [range_forIn_eq_list, show deg * numVars + 1 - 1 = deg * numVars by omega]
      exact list_forIn_id_yield_eq_foldl _ _ _
    rw [hrun]
    have hloop : ∀ (n : Nat) (hn : n ≤ deg * numVars),
        let res := (List.range' 1 n).foldl
          (fun acc i => acc.set! (polyOff + i) (acc[polyOff + i]!.add s1)) ws0
        res.size = ws.size ∧
        maskInner res g = maskInner ws0 g +
          GoldilocksExt5.toModel s1 * ∑ i : Fin n, g (polyOff + 1 + i.val) := by
      intro n
      induction n with
      | zero => intro _; simp [ws0]
      | succ n ih =>
        intro hn
        dsimp only
        rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
        have ⟨hszP, hinP⟩ := ih (by omega)
        set accP := (List.range' 1 n).foldl
          (fun acc i => acc.set! (polyOff + i) (acc[polyOff + i]!.add s1)) ws0
        have ⟨hszN, hinN⟩ := maskInner_set!_add accP (polyOff + (1 + n)) s1 g (by rw [hszP]; omega)
        refine ⟨hszN.trans hszP, ?_⟩
        rw [hinN, hinP, Fin.sum_univ_castSucc, mul_add, add_assoc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_assoc]
    have ⟨hszF, hinF⟩ := hloop (deg * numVars) le_rfl
    refine ⟨hszF, ?_⟩
    rw [hinF, hin0]
    have h2m : GoldilocksExt5.toModel (scale.mul (ext5OfNat (2 ^ numVars))) =
        GoldilocksExt5.toModel scale * ((2 ^ numVars : Nat) : Fp5Model) := by
      change GoldilocksExt5.toModel (scale * ext5OfNat (2 ^ numVars)) = _
      rw [GoldilocksExt5.toModel_mul, toModel_ext5OfNat]
    have h2m1 : GoldilocksExt5.toModel s1 =
        GoldilocksExt5.toModel scale * ((2 ^ (numVars - 1) : Nat) : Fp5Model) := by
      change GoldilocksExt5.toModel (scale * ext5OfNat (2 ^ (numVars - 1))) = _
      rw [GoldilocksExt5.toModel_mul, toModel_ext5OfNat]
    rw [h2m, h2m1]
    ring

/-- Exact `Fp5Model` inner-product refinement of `addZookEvalWeights` (Helium QC P1-5). -/
theorem addZookEvalWeights_inner (ws : Array GoldilocksExt5) (polyOff deg : Nat)
    (pt : Array GoldilocksExt5) (scale : GoldilocksExt5) (g : Nat → Fp5Model)
    (hbd : polyOff + deg * pt.size < ws.size) :
    (addZookEvalWeights ws polyOff deg pt scale).size = ws.size ∧
    maskInner (addZookEvalWeights ws polyOff deg pt scale) g =
      maskInner ws g + GoldilocksExt5.toModel scale * zookMaskEval g polyOff deg pt := by
  let ws0 := ws.set! polyOff (ws[polyOff]!.add scale)
  have ⟨hsz0, hin0⟩ := maskInner_set!_add ws polyOff scale g (by omega)
  let innerFold (j : Nat) (acc : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    ((List.range' 0 deg).foldl (fun (st : Array GoldilocksExt5 × GoldilocksExt5) e =>
      let idx := polyOff + 1 + deg * j + e
      (st.1.set! idx (st.1[idx]!.add (scale.mul st.2)), st.2.mul pt[j]!))
      (acc, pt[j]!)).1
  have hInner : ∀ (j : Nat) (hj : j < pt.size) (acc : Array GoldilocksExt5),
      acc.size = ws.size →
      (innerFold j acc).size = ws.size ∧
      maskInner (innerFold j acc) g =
        maskInner acc g + GoldilocksExt5.toModel scale *
          ∑ e : Fin deg, g (polyOff + 1 + deg * j + e.val) *
            (GoldilocksExt5.toModel (pt[j]'hj)) ^ (e.val + 1) := by
    intro j hj acc haccSz
    have hstep : ∀ (n : Nat) (hn : n ≤ deg),
        let st := (List.range' 0 n).foldl (fun (st : Array GoldilocksExt5 × GoldilocksExt5) e =>
          let idx := polyOff + 1 + deg * j + e
          (st.1.set! idx (st.1[idx]!.add (scale.mul st.2)), st.2.mul pt[j]!)) (acc, pt[j]!)
        st.1.size = ws.size ∧
        GoldilocksExt5.toModel st.2 = (GoldilocksExt5.toModel (pt[j]'hj)) ^ (n + 1) ∧
        maskInner st.1 g = maskInner acc g + GoldilocksExt5.toModel scale *
          ∑ e : Fin n, g (polyOff + 1 + deg * j + e.val) *
            (GoldilocksExt5.toModel (pt[j]'hj)) ^ (e.val + 1) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp [haccSz, getElem!_pos pt j hj]
      | succ n ih =>
        intro hn
        dsimp only
        rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_add]
        have ⟨hszP, hzpP, hinP⟩ := ih (by omega)
        set stP := (List.range' 0 n).foldl (fun (st : Array GoldilocksExt5 × GoldilocksExt5) e =>
          let idx := polyOff + 1 + deg * j + e
          (st.1.set! idx (st.1[idx]!.add (scale.mul st.2)), st.2.mul pt[j]!)) (acc, pt[j]!)
        have hmulLe : deg * j + deg ≤ deg * pt.size := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left deg hj
        have ⟨hszN, hinN⟩ := maskInner_set!_add stP.1 (polyOff + 1 + deg * j + n)
          (scale.mul stP.2) g (by omega)
        refine ⟨hszN.trans hszP, ?_, ?_⟩
        · change GoldilocksExt5.toModel (stP.2 * pt[j]!) = _
          rw [GoldilocksExt5.toModel_mul, hzpP, getElem!_pos pt j hj, pow_succ]
          ring
        · have hsm : GoldilocksExt5.toModel (scale.mul stP.2) =
              GoldilocksExt5.toModel scale * GoldilocksExt5.toModel stP.2 :=
            GoldilocksExt5.toModel_mul scale stP.2
          rw [hinN, hinP, hsm, hzpP, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          ring
    have ⟨hszD, _, hinD⟩ := hstep deg le_rfl
    exact ⟨hszD, hinD⟩
  have hrun : addZookEvalWeights ws polyOff deg pt scale =
      (List.range' 0 pt.size).foldl (fun acc j => innerFold j acc) ws0 := by
    unfold addZookEvalWeights
    have hinRun : ∀ (j : Nat) (acc : Array GoldilocksExt5),
        ((forIn (m := Id) [0:deg] (acc, pt[j]!)
          (fun e st => pure (ForInStep.yield
            (st.1.set! (polyOff + 1 + deg * j + e)
              (st.1[polyOff + 1 + deg * j + e]!.add (scale.mul st.2)),
             st.2.mul pt[j]!)))).run).1 = innerFold j acc := by
      intro j acc
      rw [range_forIn_eq_list, Nat.sub_zero]
      exact congrArg Prod.fst (list_forIn_id_yield_eq_foldl _ _ _)
    change (forIn (m := Id) [0:pt.size] ws0 (fun j acc => do
      let st ← forIn (m := Id) [0:deg] (acc, pt[j]!)
        (fun e st => pure (ForInStep.yield
          (st.1.set! (polyOff + 1 + deg * j + e)
            (st.1[polyOff + 1 + deg * j + e]!.add (scale.mul st.2)),
           st.2.mul pt[j]!)))
      pure (ForInStep.yield st.1))).run = _
    rw [range_forIn_eq_list, Nat.sub_zero]
    have heq : ∀ (js : List Nat) (init : Array GoldilocksExt5),
        (forIn (m := Id) js init (fun j acc => do
          let st ← forIn (m := Id) [0:deg] (acc, pt[j]!)
            (fun e st => pure (ForInStep.yield
              (st.1.set! (polyOff + 1 + deg * j + e)
                (st.1[polyOff + 1 + deg * j + e]!.add (scale.mul st.2)),
               st.2.mul pt[j]!)))
          pure (ForInStep.yield st.1))).run =
        js.foldl (fun acc j => innerFold j acc) init := by
      intro js
      induction js with
      | nil => intro init; rfl
      | cons j tl ih =>
        intro init
        simp only [List.forIn_cons, List.foldl_cons, Id.run_bind]
        change (forIn (m := Id) tl
          (((forIn (m := Id) [0:deg] (init, pt[j]!) _).run).1) _).run = _
        rw [hinRun j init]
        exact ih (innerFold j init)
    exact heq (List.range' 0 pt.size) ws0
  rw [hrun]
  have houter : ∀ (n : Nat) (hn : n ≤ pt.size),
      let res := (List.range' 0 n).foldl (fun acc j => innerFold j acc) ws0
      res.size = ws.size ∧
      maskInner res g = maskInner ws0 g + GoldilocksExt5.toModel scale *
        ∑ j : Fin n, ∑ e : Fin deg,
          g (polyOff + 1 + deg * j.val + e.val) *
            (GoldilocksExt5.toModel (pt[j.val]'(by omega))) ^ (e.val + 1) := by
    intro n
    induction n with
    | zero => intro _; simp [ws0]
    | succ n ih =>
      intro hn
      dsimp only
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_add]
      have ⟨hszP, hinP⟩ := ih (by omega)
      set accP := (List.range' 0 n).foldl (fun acc j => innerFold j acc) ws0
      have ⟨hszN, hinN⟩ := hInner n (by omega) accP hszP
      refine ⟨hszN, ?_⟩
      rw [hinN, hinP, Fin.sum_univ_castSucc, mul_add, add_assoc]
      simp only [Fin.val_castSucc, Fin.val_last]
  have ⟨hszF, hinF⟩ := houter pt.size le_rfl
  refine ⟨hszF, ?_⟩
  rw [hinF, hin0]
  unfold zookMaskEval
  have hsumEq :
      (∑ j : Fin pt.size, ∑ e : Fin deg,
        g (polyOff + 1 + deg * j.val + e.val) *
          (GoldilocksExt5.toModel (pt[j.val]'j.isLt)) ^ (e.val + 1)) =
      ∑ j : Fin pt.size, ∑ e : Fin deg,
        g (polyOff + 1 + deg * j.val + e.val) *
          (GoldilocksExt5.toModel (pt[j])) ^ (e.val + 1) :=
    Finset.sum_congr rfl fun _ _ => rfl
  rw [hsumEq]
  ring

/-- Exact `Fp5Model` spillover value `yCur * (lamNum * R_num(rCur) + lamDen * R_den(rCur))`
for ZK-GKR layer `k` (at `k = 0`, `R_num = pubRat * g 0, R_den = g 0`; at `k > 0`, folded child
randomizers at `layout.childRandOff[k - 1]`). -/
noncomputable def gkrSpillModel (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout) (k : Nat)
    (pubRat : GoldilocksExt5) (rCur : Array GoldilocksExt5)
    (yCur lamNum lamDen : GoldilocksExt5) : Fp5Model :=
  if k = 0 then
    GoldilocksExt5.toModel yCur *
      (GoldilocksExt5.toModel lamNum * GoldilocksExt5.toModel pubRat +
       GoldilocksExt5.toModel lamDen) * g 0
  else
    let prevSpec := layout.layers[k - 1]!
    let off := layout.childRandOff[k - 1]!
    if prevSpec.arity = 1 then
      let b0 := GoldilocksExt5.toModel (rCur[0]!)
      let rNum := (1 - b0) * g off + b0 * g (off + 1)
      let rDen := (1 - b0) * g (off + 2) + b0 * g (off + 3)
      GoldilocksExt5.toModel yCur *
        (GoldilocksExt5.toModel lamNum * rNum + GoldilocksExt5.toModel lamDen * rDen)
    else
      let b0 := GoldilocksExt5.toModel (rCur[0]!)
      let b1 := GoldilocksExt5.toModel (rCur[1]!)
      let w0 := (1 - b0) * (1 - b1)
      let w1 := b0 * (1 - b1)
      let w2 := (1 - b0) * b1
      let w3 := b0 * b1
      let rNum := w0 * g off + w1 * g (off + 1) + w2 * g (off + 2) + w3 * g (off + 3)
      let rDen := w0 * g (off + 4) + w1 * g (off + 5) + w2 * g (off + 6) + w3 * g (off + 7)
      GoldilocksExt5.toModel yCur *
        (GoldilocksExt5.toModel lamNum * rNum + GoldilocksExt5.toModel lamDen * rDen)

/-- Exact `Fp5Model` inner-product refinement of `addGkrSpillWeights` (Helium QC P1-5). -/
theorem addGkrSpillWeights_inner (ws : Array GoldilocksExt5) (layout : Hop4ZkMaskLayout)
    (k : Nat) (pubRat : GoldilocksExt5) (rCur : Array GoldilocksExt5)
    (yCur lamNum lamDen scale : GoldilocksExt5) (g : Nat → Fp5Model)
    (hbd : if k = 0 then 0 < ws.size
           else layout.childRandOff[k - 1]! +
                (if layout.layers[k - 1]!.arity = 1 then 4 else 8) ≤ ws.size) :
    (addGkrSpillWeights ws layout k pubRat rCur yCur lamNum lamDen scale).size = ws.size ∧
    maskInner (addGkrSpillWeights ws layout k pubRat rCur yCur lamNum lamDen scale) g =
      maskInner ws g +
        GoldilocksExt5.toModel scale * gkrSpillModel g layout k pubRat rCur yCur lamNum lamDen := by
  unfold addGkrSpillWeights gkrSpillModel
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte] at hbd ⊢
    have ⟨hsz, hin⟩ := maskInner_set!_add ws 0
      (scale.mul (yCur.mul ((lamNum.mul pubRat).add lamDen))) g hbd
    refine ⟨hsz, ?_⟩
    rw [hin]
    simp only [toModel_dot_mul, toModel_dot_add]
    ring
  · have hbeq : (k == 0) = false := beq_false_of_ne hk0
    simp only [hbeq, Bool.false_eq_true, hk0, ↓reduceIte] at hbd ⊢
    set off := layout.childRandOff[k - 1]!
    by_cases har : layout.layers[k - 1]!.arity = 1
    · simp only [har, beq_self_eq_true, ↓reduceIte] at hbd ⊢
      let sy := scale.mul yCur
      let b0 := rCur[0]!
      let omb0 := GoldilocksExt5.one.sub b0
      let d0 := sy.mul (lamNum.mul omb0)
      let d1 := sy.mul (lamNum.mul b0)
      let d2 := sy.mul (lamDen.mul omb0)
      let d3 := sy.mul (lamDen.mul b0)
      let w0 := ws.set! off (ws[off]!.add d0)
      let w1 := w0.set! (off + 1) (w0[off + 1]!.add d1)
      let w2 := w1.set! (off + 2) (w1[off + 2]!.add d2)
      have ⟨hsz0, hin0⟩ := maskInner_set!_add ws off d0 g (by omega)
      have ⟨hsz1, hin1⟩ := maskInner_set!_add w0 (off + 1) d1 g (by rw [hsz0]; omega)
      have ⟨hsz2, hin2⟩ := maskInner_set!_add w1 (off + 2) d2 g (by rw [hsz1, hsz0]; omega)
      have ⟨hsz3, hin3⟩ := maskInner_set!_add w2 (off + 3) d3 g (by rw [hsz2, hsz1, hsz0]; omega)
      refine ⟨hsz3.trans (hsz2.trans (hsz1.trans hsz0)), ?_⟩
      rw [hin3, hin2, hin1, hin0]
      simp only [d0, d1, d2, d3, sy, b0, omb0, toModel_dot_mul, toModel_dot_sub, ext5_one_toModel]
      ring
    · have hbeqA : (layout.layers[k - 1]!.arity == 1) = false := beq_false_of_ne har
      simp only [har, hbeqA, Bool.false_eq_true, ↓reduceIte] at hbd ⊢
      let sy := scale.mul yCur
      let b0 := rCur[0]!
      let b1 := rCur[1]!
      let omb0 := GoldilocksExt5.one.sub b0
      let omb1 := GoldilocksExt5.one.sub b1
      let q0 := omb0.mul omb1
      let q1 := b0.mul omb1
      let q2 := omb0.mul b1
      let q3 := b0.mul b1
      let d0 := sy.mul (lamNum.mul q0)
      let d1 := sy.mul (lamNum.mul q1)
      let d2 := sy.mul (lamNum.mul q2)
      let d3 := sy.mul (lamNum.mul q3)
      let d4 := sy.mul (lamDen.mul q0)
      let d5 := sy.mul (lamDen.mul q1)
      let d6 := sy.mul (lamDen.mul q2)
      let d7 := sy.mul (lamDen.mul q3)
      let w0 := ws.set! off (ws[off]!.add d0)
      let w1 := w0.set! (off + 1) (w0[off + 1]!.add d1)
      let w2 := w1.set! (off + 2) (w1[off + 2]!.add d2)
      let w3 := w2.set! (off + 3) (w2[off + 3]!.add d3)
      let w4 := w3.set! (off + 4) (w3[off + 4]!.add d4)
      let w5 := w4.set! (off + 5) (w4[off + 5]!.add d5)
      let w6 := w5.set! (off + 6) (w5[off + 6]!.add d6)
      have ⟨hsz0, hin0⟩ := maskInner_set!_add ws off d0 g (by omega)
      have ⟨hsz1, hin1⟩ := maskInner_set!_add w0 (off + 1) d1 g (by rw [hsz0]; omega)
      have ⟨hsz2, hin2⟩ := maskInner_set!_add w1 (off + 2) d2 g (by rw [hsz1, hsz0]; omega)
      have ⟨hsz3, hin3⟩ := maskInner_set!_add w2 (off + 3) d3 g (by rw [hsz2, hsz1, hsz0]; omega)
      have ⟨hsz4, hin4⟩ := maskInner_set!_add w3 (off + 4) d4 g (by rw [hsz3, hsz2, hsz1, hsz0]; omega)
      have ⟨hsz5, hin5⟩ := maskInner_set!_add w4 (off + 5) d5 g (by rw [hsz4, hsz3, hsz2, hsz1, hsz0]; omega)
      have ⟨hsz6, hin6⟩ := maskInner_set!_add w5 (off + 6) d6 g (by rw [hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; omega)
      have ⟨hsz7, hin7⟩ := maskInner_set!_add w6 (off + 7) d7 g (by rw [hsz6, hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; omega)
      refine ⟨hsz7.trans (hsz6.trans (hsz5.trans (hsz4.trans (hsz3.trans (hsz2.trans (hsz1.trans hsz0)))))), ?_⟩
      rw [hin7, hin6, hin5, hin4, hin3, hin2, hin1, hin0]
      simp only [d0, d1, d2, d3, d4, d5, d6, d7, q0, q1, q2, q3, sy, b0, b1, omb0, omb1,
        toModel_dot_mul, toModel_dot_sub, ext5_one_toModel]
      ring

/-- Exact `2 * records.size + 4` ZOOK mask-equation discrepancies in `Fp5Model` batched under
powers of `eta` by `buildHop4ZkMaskBatch`:
- For each GKR layer `k`:
  `(∑ G_k - spill_k - offset_k)` and `(G_k(u_l, y_next) - g_eval_k)`,
- For outer degree-5 AIR sumcheck:
  `(∑ g_air - spill_final - offset_air)` and `(g_air(z_air_ext) - mask_eval_air)`,
- For degree-2 shift-batching sumcheck:
  `(∑ g_sh - offset_sh)` and `(g_sh(z_sh_ext) - mask_eval_sh)`. -/
noncomputable def hop4ZkMaskDiscrepancies (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout)
    (pubRat : GoldilocksExt5) (records : Array GkrZkLayerRecord)
    (rLu : Array GoldilocksExt5) (yFinal lamNum lamDen offsetAir : GoldilocksExt5)
    (zAirExt : Array GoldilocksExt5) (maskEvalAir offsetSh : GoldilocksExt5)
    (zShExt : Array GoldilocksExt5) (maskEvalSh : GoldilocksExt5) : List Fp5Model :=
  let gkrList := (List.range records.size).flatMap fun k =>
    let rRec := records[k]!
    let polyOff := layout.gkrPolyOff[k]!
    [ zookMaskHypercubeSum g polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg -
        gkrSpillModel g layout k pubRat rRec.rCur rRec.yCur GoldilocksExt5.one rRec.lam -
        GoldilocksExt5.toModel rRec.offset,
      zookMaskEval g polyOff rRec.spec.deg (rRec.uL.push rRec.yNext) -
        GoldilocksExt5.toModel rRec.gEval ]
  gkrList ++
  [ zookMaskHypercubeSum g layout.airPolyOff (layout.m - 1) 5 -
      gkrSpillModel g layout records.size pubRat rLu yFinal lamNum lamDen -
      GoldilocksExt5.toModel offsetAir,
    zookMaskEval g layout.airPolyOff 5 zAirExt - GoldilocksExt5.toModel maskEvalAir,
    zookMaskHypercubeSum g layout.shPolyOff (layout.m + 1) 2 - GoldilocksExt5.toModel offsetSh,
    zookMaskEval g layout.shPolyOff 2 zShExt - GoldilocksExt5.toModel maskEvalSh ]

/-- Slot-bounds preconditions ensuring every slot written by `buildHop4ZkMaskBatch` fits strictly
inside `layout.totalSlots`. -/
structure Hop4ZkBatchSlotBounds (layout : Hop4ZkMaskLayout) (records : Array GkrZkLayerRecord)
    (zAirExt zShExt : Array GoldilocksExt5) : Prop where
  h0      : 0 < layout.totalSlots
  hGkr    : ∀ k < records.size,
    let rRec := records[k]!
    layout.gkrPolyOff[k]! + rRec.spec.deg * (rRec.spec.bitDepth + 1) < layout.totalSlots ∧
    layout.gkrPolyOff[k]! + rRec.spec.deg * (rRec.uL.size + 1) < layout.totalSlots ∧
    (k > 0 → layout.childRandOff[k - 1]! + (if layout.layers[k - 1]!.arity = 1 then 4 else 8) ≤ layout.totalSlots)
  hSpillF : if records.size = 0 then 0 < layout.totalSlots
            else layout.childRandOff[records.size - 1]! +
                 (if layout.layers[records.size - 1]!.arity = 1 then 4 else 8) ≤ layout.totalSlots
  hAirSum : layout.airPolyOff + 5 * (layout.m - 1) < layout.totalSlots
  hAirEv  : layout.airPolyOff + 5 * zAirExt.size < layout.totalSlots
  hShSum  : layout.shPolyOff + 2 * (layout.m + 1) < layout.totalSlots
  hShEv   : layout.shPolyOff + 2 * zShExt.size < layout.totalSlots

private theorem residualsPoly_eval_append (a b : List Fp5Model) (x : Fp5Model) :
    (residualsPoly (a ++ b)).eval x =
      (residualsPoly a).eval x + x ^ a.length * (residualsPoly b).eval x := by
  induction a with
  | nil => simp [residualsPoly]
  | cons hd tl ih =>
    simp only [List.cons_append, residualsPoly, eval_add, eval_C, eval_mul, eval_X,
      List.length_cons, pow_succ']
    rw [ih]
    ring

/-- **End-to-End Semantic Refinement of `buildHop4ZkMaskBatch` (Helium QC P1-5):**
Under valid layout slot bounds `hb`, `(msbWeights, maskComb) := buildHop4ZkMaskBatch ...` satisfies:
1. `msbWeights.size = layout.totalSlots`, AND
2. `maskInner msbWeights g - maskComb.toModel = (residualsPoly (hop4ZkMaskDiscrepancies ...)).eval eta.toModel`! -/
theorem buildHop4ZkMaskBatch_inner (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout)
    (pubRat : GoldilocksExt5) (records : Array GkrZkLayerRecord)
    (rLu : Array GoldilocksExt5) (yFinal lamNum lamDen offsetAir : GoldilocksExt5)
    (zAirExt : Array GoldilocksExt5) (maskEvalAir offsetSh : GoldilocksExt5)
    (zShExt : Array GoldilocksExt5) (maskEvalSh eta : GoldilocksExt5)
    (hb : Hop4ZkBatchSlotBounds layout records zAirExt zShExt) :
    let res := buildHop4ZkMaskBatch layout pubRat records rLu yFinal lamNum lamDen offsetAir
      zAirExt maskEvalAir offsetSh zShExt maskEvalSh eta
    res.1.size = layout.totalSlots ∧
    maskInner res.1 g - GoldilocksExt5.toModel res.2 =
      (residualsPoly (hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
        lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh)).eval
        (GoldilocksExt5.toModel eta) := by
  let stepK : (Array GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) → Nat →
      (Array GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) := fun st k =>
    let (wSlots, maskComb, etaPow) := st
    let rRec := records[k]!
    let polyOff := layout.gkrPolyOff[k]!
    let w1 := addZookSumWeights wSlots polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg etaPow
    let w2 := addGkrSpillWeights w1 layout k pubRat rRec.rCur rRec.yCur
      GoldilocksExt5.one rRec.lam etaPow.neg
    let m1 := maskComb.add (etaPow.mul rRec.offset)
    let e1 := etaPow.mul eta
    let w3 := addZookEvalWeights w2 polyOff rRec.spec.deg (rRec.uL.push rRec.yNext) e1
    let m2 := m1.add (e1.mul rRec.gEval)
    let e2 := e1.mul eta
    (w3, m2, e2)
  let initSt : Array GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 :=
    (Array.replicate layout.totalSlots GoldilocksExt5.zero, GoldilocksExt5.zero, GoldilocksExt5.one)
  -- Express the GKR `for k in [0:records.size]` loop as a `List.range` foldl
  have hLoopInv : ∀ (n : Nat) (hn : n ≤ records.size),
      let st := (List.range' 0 n).foldl stepK initSt
      let disc := (List.range n).flatMap fun k =>
        let rRec := records[k]!
        let polyOff := layout.gkrPolyOff[k]!
        [ zookMaskHypercubeSum g polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg -
            gkrSpillModel g layout k pubRat rRec.rCur rRec.yCur GoldilocksExt5.one rRec.lam -
            GoldilocksExt5.toModel rRec.offset,
          zookMaskEval g polyOff rRec.spec.deg (rRec.uL.push rRec.yNext) -
            GoldilocksExt5.toModel rRec.gEval ]
      st.1.size = layout.totalSlots ∧
      GoldilocksExt5.toModel st.2.2 = (GoldilocksExt5.toModel eta) ^ (2 * n) ∧
      disc.length = 2 * n ∧
      maskInner st.1 g - GoldilocksExt5.toModel st.2.1 =
        (residualsPoly disc).eval (GoldilocksExt5.toModel eta) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by simp [initSt], by simp [initSt, ext5_one_toModel], rfl, ?_⟩
      simp [initSt, maskInner, residualsPoly, ext5_zero_toModel]
    | succ n ih =>
      intro hn
      dsimp only
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_add]
      have ⟨hszP, hetaP, hlenP, hinP⟩ := ih (by omega)
      set stP := (List.range' 0 n).foldl stepK initSt
      have ⟨h1, h2, h3⟩ := hb.hGkr n (by omega)
      have hspBd : if n = 0 then 0 < (addZookSumWeights stP.1 (layout.gkrPolyOff[n]!)
          (records[n]!.spec.bitDepth + 1) records[n]!.spec.deg stP.2.2).size
        else layout.childRandOff[n - 1]! + (if layout.layers[n - 1]!.arity = 1 then 4 else 8) ≤
          (addZookSumWeights stP.1 (layout.gkrPolyOff[n]!)
            (records[n]!.spec.bitDepth + 1) records[n]!.spec.deg stP.2.2).size := by
        have hszW1 := (addZookSumWeights_inner stP.1 (layout.gkrPolyOff[n]!)
          (records[n]!.spec.bitDepth + 1) records[n]!.spec.deg stP.2.2 g (by omega)).1
        rw [hszW1, hszP]
        by_cases hn0 : n = 0
        · simp [hn0, hb.h0]
        · simp [hn0, h3 (Nat.pos_of_ne_zero hn0)]
      let w1 := addZookSumWeights stP.1 (layout.gkrPolyOff[n]!)
        (records[n]!.spec.bitDepth + 1) records[n]!.spec.deg stP.2.2
      have ⟨hszW1, hinW1⟩ := addZookSumWeights_inner stP.1 (layout.gkrPolyOff[n]!)
        (records[n]!.spec.bitDepth + 1) records[n]!.spec.deg stP.2.2 g (by rw [hszP]; exact h1)
      let w2 := addGkrSpillWeights w1 layout n pubRat
        records[n]!.rCur records[n]!.yCur GoldilocksExt5.one records[n]!.lam stP.2.2.neg
      have ⟨hszW2, hinW2⟩ := addGkrSpillWeights_inner w1 layout n pubRat
        records[n]!.rCur records[n]!.yCur GoldilocksExt5.one records[n]!.lam stP.2.2.neg g hspBd
      have ⟨hszW3, hinW3⟩ := addZookEvalWeights_inner w2 (layout.gkrPolyOff[n]!)
        records[n]!.spec.deg (records[n]!.uL.push records[n]!.yNext) (stP.2.2.mul eta) g
        (by rw [hszW2, hszW1, hszP, Array.size_push]; exact h2)
      refine ⟨hszW3.trans (hszW2.trans (hszW1.trans hszP)), ?_, ?_, ?_⟩
      · dsimp only [stepK]
        change GoldilocksExt5.toModel ((stP.2.2 * eta) * eta) = _
        rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_mul, hetaP,
            show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pow_succ, pow_succ]
      · rw [List.range_succ, List.flatMap_append, List.length_append, hlenP]; simp; omega
      · rw [List.range_succ, List.flatMap_append, residualsPoly_eval_append, hlenP]
        dsimp only [stepK]
        rw [hinW3, hinW2, hinW1]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, residualsPoly,
          eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero,
          toModel_dot_add, toModel_dot_mul, toModel_dot_neg, hetaP]
        linear_combination hinP
  -- Unfold `buildHop4ZkMaskBatch` to `stGkr` followed by AIR & Shift updates
  set stGkr := (List.range' 0 records.size).foldl stepK initSt
  have hBody : buildHop4ZkMaskBatch layout pubRat records rLu yFinal lamNum lamDen offsetAir
      zAirExt maskEvalAir offsetSh zShExt maskEvalSh eta =
      let (wSlots, maskComb, etaPow) := stGkr
      let wA1 := addZookSumWeights wSlots layout.airPolyOff (layout.m - 1) 5 etaPow
      let wA2 := addGkrSpillWeights wA1 layout records.size pubRat rLu yFinal lamNum lamDen etaPow.neg
      let mA1 := maskComb.add (etaPow.mul offsetAir)
      let eA1 := etaPow.mul eta
      let wA3 := addZookEvalWeights wA2 layout.airPolyOff 5 zAirExt eA1
      let mA2 := mA1.add (eA1.mul maskEvalAir)
      let eA2 := eA1.mul eta
      let wS1 := addZookSumWeights wA3 layout.shPolyOff (layout.m + 1) 2 eA2
      let mS1 := mA2.add (eA2.mul offsetSh)
      let eS1 := eA2.mul eta
      let wS2 := addZookEvalWeights wS1 layout.shPolyOff 2 zShExt eS1
      let mS2 := mS1.add (eS1.mul maskEvalSh)
      (wS2, mS2) := by
    unfold buildHop4ZkMaskBatch
    have hLoopEq : (forIn (m := Id) [0:records.size] initSt
        (fun k st => pure (ForInStep.yield (stepK st k)))).run = stGkr := by
      rw [range_forIn_eq_list, Nat.sub_zero]
      exact list_forIn_id_yield_eq_foldl _ _ _
    change (Id.run (do
      let st ← forIn (m := Id) [0:records.size] initSt
        (fun k st => pure (ForInStep.yield (stepK st k)))
      let (wSlots, maskComb, etaPow) := st
      let wA1 := addZookSumWeights wSlots layout.airPolyOff (layout.m - 1) 5 etaPow
      let wA2 := addGkrSpillWeights wA1 layout records.size pubRat rLu yFinal lamNum lamDen etaPow.neg
      let mA1 := maskComb.add (etaPow.mul offsetAir)
      let eA1 := etaPow.mul eta
      let wA3 := addZookEvalWeights wA2 layout.airPolyOff 5 zAirExt eA1
      let mA2 := mA1.add (eA1.mul maskEvalAir)
      let eA2 := eA1.mul eta
      let wS1 := addZookSumWeights wA3 layout.shPolyOff (layout.m + 1) 2 eA2
      let mS1 := mA2.add (eA2.mul offsetSh)
      let eS1 := eA2.mul eta
      let wS2 := addZookEvalWeights wS1 layout.shPolyOff 2 zShExt eS1
      let mS2 := mS1.add (eS1.mul maskEvalSh)
      return (wS2, mS2))) = _
    simp only [Id.run_bind, hLoopEq]; rfl
  have ⟨hszG, hetaG, hlenG, hinG⟩ := hLoopInv records.size le_rfl
  change GoldilocksExt5.toModel stGkr.2.2 = (GoldilocksExt5.toModel eta) ^ (2 * records.size) at hetaG
  change maskInner stGkr.1 g - GoldilocksExt5.toModel stGkr.2.1 = _ at hinG
  let wA1 := addZookSumWeights stGkr.1 layout.airPolyOff (layout.m - 1) 5 stGkr.2.2
  have ⟨hszA1, hinA1⟩ := addZookSumWeights_inner stGkr.1 layout.airPolyOff (layout.m - 1) 5
    stGkr.2.2 g (by rw [hszG]; exact hb.hAirSum)
  have hspFBd : if records.size = 0 then
      0 < wA1.size
    else layout.childRandOff[records.size - 1]! +
      (if layout.layers[records.size - 1]!.arity = 1 then 4 else 8) ≤ wA1.size := by
    rw [hszA1, hszG]; exact hb.hSpillF
  let wA2 := addGkrSpillWeights wA1 layout records.size pubRat rLu yFinal
    lamNum lamDen stGkr.2.2.neg
  have ⟨hszA2, hinA2⟩ := addGkrSpillWeights_inner wA1 layout records.size pubRat rLu yFinal
    lamNum lamDen stGkr.2.2.neg g hspFBd
  let wA3 := addZookEvalWeights wA2 layout.airPolyOff 5 zAirExt (stGkr.2.2.mul eta)
  have ⟨hszA3, hinA3⟩ := addZookEvalWeights_inner wA2 layout.airPolyOff 5 zAirExt
    (stGkr.2.2.mul eta) g (by rw [hszA2, hszA1, hszG]; exact hb.hAirEv)
  let wS1 := addZookSumWeights wA3 layout.shPolyOff (layout.m + 1) 2 ((stGkr.2.2.mul eta).mul eta)
  have ⟨hszS1, hinS1⟩ := addZookSumWeights_inner wA3 layout.shPolyOff (layout.m + 1) 2
    ((stGkr.2.2.mul eta).mul eta) g (by rw [hszA3, hszA2, hszA1, hszG]; exact hb.hShSum)
  have ⟨hszS2, hinS2⟩ := addZookEvalWeights_inner wS1 layout.shPolyOff 2 zShExt
    (((stGkr.2.2.mul eta).mul eta).mul eta) g
    (by rw [hszS1, hszA3, hszA2, hszA1, hszG]; exact hb.hShEv)
  dsimp only
  rw [hBody]
  dsimp only
  refine ⟨hszS2.trans (hszS1.trans (hszA3.trans (hszA2.trans (hszA1.trans hszG)))), ?_⟩
  unfold hop4ZkMaskDiscrepancies
  rw [residualsPoly_eval_append, hlenG, hinS2, hinS1, hinA3, hinA2, hinA1]
  simp only [residualsPoly, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero,
    toModel_dot_add, toModel_dot_mul, toModel_dot_neg, hetaG]
  linear_combination hinG

/-- **`eta`-Batching Schwartz-Zippel Soundness for `buildHop4ZkMaskBatch` (Helium QC P1-5):**
If ANY of the `2 * records.size + 4` ZOOK mask equations (GKR layer `offset_k` / `g_eval_k`,
outer AIR `offset_air` / `mask_eval_air`, or shift-batching `offset_sh` / `mask_eval_sh`) fails
against the committed MSB mask `g`, then the batched functional `⟨msbWeights, g⟩ = maskComb`
holds for at most `(2 * records.size + 4) / p^5` of challenges `eta ∈ Fp5Model`! -/
theorem buildHop4ZkMaskBatch_eta_schwartz_zippel (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout)
    (pubRat : GoldilocksExt5) (records : Array GkrZkLayerRecord)
    (rLu : Array GoldilocksExt5) (yFinal lamNum lamDen offsetAir : GoldilocksExt5)
    (zAirExt : Array GoldilocksExt5) (maskEvalAir offsetSh : GoldilocksExt5)
    (zShExt : Array GoldilocksExt5) (maskEvalSh : GoldilocksExt5)
    (hfail : ∃ d ∈ hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh, d ≠ 0) :
    FractionLE (fun η : Fp5Model =>
      (residualsPoly (hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
        lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh)).eval η = 0)
      (((2 * records.size + 4 : Nat) : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  have hsz := foldResiduals_schwartz_zippel hfail
  have hlen : (hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh).length =
      2 * records.size + 4 := by
    unfold hop4ZkMaskDiscrepancies
    rw [List.length_append]
    have h1 : ((List.range records.size).flatMap fun k =>
        let rRec := records[k]!
        let polyOff := layout.gkrPolyOff[k]!
        [ zookMaskHypercubeSum g polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg -
            gkrSpillModel g layout k pubRat rRec.rCur rRec.yCur GoldilocksExt5.one rRec.lam -
            GoldilocksExt5.toModel rRec.offset,
          zookMaskEval g polyOff rRec.spec.deg (rRec.uL.push rRec.yNext) -
            GoldilocksExt5.toModel rRec.gEval ]).length = 2 * records.size := by
      rw [List.length_flatMap]
      simp [List.map_const', List.sum_replicate, Nat.mul_comm]
    rw [h1]; simp
  simpa [hlen] using hsz

end Cryptix.CertiWHIR.Exec.Hop4AirSound
