import Cryptix.CertiWHIR.Hop4Air
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound
import CryptixProofs.CertiWHIR.Exec.TraceExtract.BaseFieldExtract
import CryptixProofs.CertiWHIR.Exec.TraceExtract.SumcheckPrimitives

/-!
# Boundary 1, Stage 1B: Shift-Batching Kernel Refinements & `120`-Slot `(W_cur, W_shift)` Extraction

Closes the degree-2 shift-batching sumcheck (`Hop4Air.lean` §4.3 Step 5, both Transparent `m`-round
and ZK `(m+1)`-round with `ExtraMaskOpening`) into exact multilinear identities on all `120`
slots (`80` banked current evaluations `wCur` + `40` shifted predecessor evaluations `wShift`):

1. **Exact `GoldilocksExt5 ≃ Fp5Model` Bijection & Bit-Vector Indexing:**
   - `ext5OfFp5` (`toModel_ext5OfFp5`, `ext5OfFp5_toModel`), `bitsOfNat` (`natOfBits_bitsOfNat`,
     `bitsOfNat_natOfBits`).
2. **Multilinear Routing Kernel Refinements (`eqSucc`, `eqPiA..D`, `evalShiftBatchWeights`):**
   - `eqSuccM`, `eqPiAM`, `eqPiBM`, `eqPiCM`, `eqPiDM`: exact `Fp5Model` refinements of the
     executable `Blake2b512Air` routing kernels.
   - Multilinearity in BOTH arguments + exact Boolean indicator semantics (`natOfBits z = natOfBits y + 1`
     and `(piA, piB, piC, piD)` with `h = 0` wrap-around blocked).
   - `shiftBatchIntegrand_hasCoordDeg_two` & `shiftBatch_hypercubeSum_eq`:
     the hypercube sum of `shiftBatchIntegrand` equals EXACTLY
     `shiftBatchInitialClaim (mleMacroRow W zHi) (mleShiftIn W zHi) z0 z1 muA muB muC muD gammaSh`!
3. **Exact Causal Reverse-Peeling Soundness (`BadShiftBatchTrans` & `BadShiftBatchZk`):**
   - Peels challenges in strict reverse Fiat-Shamir order (`gammaSh` → `muD` → `muC` → `muB` → `muA` → `(z0, z1)`),
     giving exact Schwartz-Zippel bad-event bounds:
     * Transparent: `≤ (2 * m + 26) / p^5` (`2*m` sumcheck rounds + `20` `gammaSh` + `4` `muA..D` + `2` `(z0, z1)`),
     * ZK: `≤ (2 * (m + 1) + 26 + (2 * K + 4)) / p^5` (+ `2 / p^5` for `ExtraMaskOpening` `betaMask`/`zookRho`).
   - `shiftBatch_extract_transparent`: `¬ BadShiftBatchTrans → wCur = mleMacroRow W zHi ∧ wShift = mleShiftIn W zHi`.
   - `shiftBatch_extract_zk`: `¬ BadShiftBatchZk → wCur = mleMacroRow_zM WExt zHi zM ∧ wShift = mleShiftIn_zM WExt zHi zM ∧ (∀ d ∈ hop4ZkMaskDiscrepancies ..., d = 0)`.
-/

set_option autoImplicit false

noncomputable section

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

private theorem range_forIn_eq_list {m : Type → Type} [Monad m] [LawfulMonad m]
    {β : Type} (a b : Nat) (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [a:b] init f = forIn (List.range' a (b - a)) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

/-! ## 1. Exact `GoldilocksExt5 ≃ Fp5Model` Bijection & Bit-Vector Indexing -/

/-- Inverse of `GoldilocksExt5.toModel`: reconstructs the canonical `GoldilocksExt5` element
representing `y : Fp5Model`. -/
def ext5OfFp5 (y : Fp5Model) : GoldilocksExt5 :=
  ⟨Goldilocks.ofNat y.c0.val, Goldilocks.ofNat y.c1.val, Goldilocks.ofNat y.c2.val,
   Goldilocks.ofNat y.c3.val, Goldilocks.ofNat y.c4.val⟩

theorem toModel_ext5OfFp5 (y : Fp5Model) :
    GoldilocksExt5.toModel (ext5OfFp5 y) = y := by
  ext <;> simp [ext5OfFp5, GoldilocksExt5.toModel, toZMod_ofNat]

theorem ext5OfFp5_toModel (x : GoldilocksExt5) :
    ext5OfFp5 (GoldilocksExt5.toModel x) = x :=
  toModel_injective (toModel_ext5OfFp5 (GoldilocksExt5.toModel x))

theorem ext5OfFp5_zero : ext5OfFp5 0 = GoldilocksExt5.zero :=
  toModel_injective (by rw [toModel_ext5OfFp5, ext5_toModel_zero])

theorem ext5OfFp5_one : ext5OfFp5 1 = GoldilocksExt5.one :=
  toModel_injective (by rw [toModel_ext5OfFp5, ext5_toModel_one])

theorem ext5OfFp5_add (a b : Fp5Model) :
    ext5OfFp5 (a + b) = (ext5OfFp5 a).add (ext5OfFp5 b) :=
  toModel_injective (by rw [toModel_ext5OfFp5, ext5_toModel_add, toModel_ext5OfFp5, toModel_ext5OfFp5])

theorem ext5OfFp5_sub (a b : Fp5Model) :
    ext5OfFp5 (a - b) = (ext5OfFp5 a).sub (ext5OfFp5 b) :=
  toModel_injective (by rw [toModel_ext5OfFp5, ext5_toModel_sub, toModel_ext5OfFp5, toModel_ext5OfFp5])

theorem ext5OfFp5_mul (a b : Fp5Model) :
    ext5OfFp5 (a * b) = (ext5OfFp5 a).mul (ext5OfFp5 b) :=
  toModel_injective (by rw [toModel_ext5OfFp5, ext5_toModel_mul, toModel_ext5OfFp5, toModel_ext5OfFp5])

theorem ext5OfFp5_neg (a : Fp5Model) :
    ext5OfFp5 (-a) = (ext5OfFp5 a).neg :=
  toModel_injective (by rw [toModel_ext5OfFp5, ext5_toModel_neg, toModel_ext5OfFp5])

theorem ext5OfFp5_embedHom (a : Goldilocks) :
    ext5OfFp5 (Fp5Model.embedHom (Goldilocks.toZMod a)) = GoldilocksExt5.embed a :=
  toModel_injective (by
    rw [toModel_ext5OfFp5]
    exact (goldilocksExt5_fieldModel.embed a).symm)

theorem ext5OfFp5_bitF (b : Bool) :
    ext5OfFp5 (bitF b) = if b then GoldilocksExt5.one else GoldilocksExt5.zero := by
  cases b <;> simp [bitF, ext5OfFp5_zero, ext5OfFp5_one]

/-- Extract LSB-first `k`-bit Boolean vector of natural number `n`. -/
def bitsOfNat (k n : ℕ) : Fin k → Bool :=
  fun i => n.testBit i.val

theorem natOfBits_eq_sum : ∀ {k : ℕ} (b : Fin k → Bool),
    natOfBits b = ∑ i : Fin k, if b i then 2 ^ i.val else 0
  | 0, b => by simp [natOfBits]
  | k + 1, b => by
    have hcons : b = Fin.cons (b 0) (b ∘ Fin.succ) := by
      funext i; refine Fin.cases (by simp) (fun j => by simp) i
    conv_lhs => rw [hcons, natOfBits_cons]
    rw [natOfBits_eq_sum (b ∘ Fin.succ), Fin.sum_univ_succ, Finset.mul_sum]
    have htail : (∑ i : Fin k, 2 * (if (b ∘ Fin.succ) i then 2 ^ i.val else 0)) =
        ∑ i : Fin k, if b i.succ then 2 ^ i.succ.val else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply]
      by_cases hbi : b i.succ = true <;> simp [hbi, pow_succ, mul_comm]
    rw [htail]
    cases b 0 <;> simp

theorem testBit_natOfBits : ∀ {k : ℕ} (b : Fin k → Bool) (j : ℕ),
    (natOfBits b).testBit j = if h : j < k then b ⟨j, h⟩ else false
  | 0, b, j => by simp [natOfBits]
  | k + 1, b, j => by
    have hcons : b = Fin.cons (b 0) (b ∘ Fin.succ) := by
      funext i; refine Fin.cases (by simp) (fun j => by simp) i
    conv_lhs => rw [hcons, natOfBits_cons]
    cases j with
    | zero =>
      cases hb0 : b 0 <;> simp [hb0, Nat.testBit_zero]
    | succ j' =>
      have hshift : ((if b 0 = true then 1 else 0) + 2 * natOfBits (b ∘ Fin.succ)).testBit (j' + 1) =
          (natOfBits (b ∘ Fin.succ)).testBit j' := by
        cases b 0
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.testBit_succ]
          rw [Nat.mul_div_right _ (by decide : 0 < 2)]
        · simp only [↓reduceIte, Nat.testBit_succ]
          have : (1 + 2 * natOfBits (b ∘ Fin.succ)) / 2 = natOfBits (b ∘ Fin.succ) := by omega
          rw [this]
      rw [hshift, testBit_natOfBits (b ∘ Fin.succ) j']
      by_cases hj : j' < k
      · have hj1 : j' + 1 < k + 1 := by omega
        simp [hj, hj1]
      · have hj1 : ¬ j' + 1 < k + 1 := by omega
        simp [hj, hj1]

theorem bitsOfNat_natOfBits {k : ℕ} (b : Fin k → Bool) :
    bitsOfNat k (natOfBits b) = b := by
  funext i
  simp [bitsOfNat, testBit_natOfBits, i.isLt]

theorem natOfBits_bitsOfNat {k n : ℕ} (hn : n < 2 ^ k) :
    natOfBits (bitsOfNat k n) = n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_natOfBits]
  by_cases hj : j < k
  · simp [hj, bitsOfNat]
  · simp only [hj, ↓reduceDIte]
    have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn hpow)).symm

theorem natOfBits_injective {k : ℕ} : Function.Injective (natOfBits (m := k)) := by
  intro a b h
  have := congrArg (bitsOfNat k) h
  rwa [bitsOfNat_natOfBits, bitsOfNat_natOfBits] at this

/-- Explicit equivalence between `Fin k → Bool` and `Fin (2 ^ k)`. -/
def bitsFinEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) where
  toFun b := ⟨natOfBits b, natOfBits_lt b⟩
  invFun g := bitsOfNat k g.val
  left_inv b := bitsOfNat_natOfBits b
  right_inv g := Fin.ext (natOfBits_bitsOfNat g.isLt)

/-! ## 2. `Fp5Model` Multilinear Specifications for `eqSucc`, `eqPiA..D`, & `evalShiftBatchWeights` -/

/-- `Fp5Model` odd-characteristic single-bit equality `(1 - a)(1 - b) + a * b`. -/
def eqBitM (a b : Fp5Model) : Fp5Model := (1 - a) * (1 - b) + a * b

theorem eqBit_refines (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (eqBit a b) =
      eqBitM (GoldilocksExt5.toModel a) (GoldilocksExt5.toModel b) := by
  unfold eqBit eqBitM
  rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_sub,
    ext5_toModel_mul, ext5_toModel_one]

theorem eqBitM_bool (a b : Bool) :
    eqBitM (bitF a) (bitF b) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [eqBitM, bitF]

theorem eqPoly_eq_prod_eqBitM {k : ℕ} (x y : Fin k → Fp5Model) :
    eqPoly x y = ∏ i : Fin k, eqBitM (x i) (y i) := rfl

/-- `Fp5Model` multilinear successor kernel `eq_succ(y, z)`:
`∑_{j < k} (∏_{i < j} y_i * (1 - z_i)) * ((1 - y_j) * z_j) * (∏_{i > j} eq(y_i, z_i))`. -/
def eqSuccM {k : ℕ} (y z : Fin k → Fp5Model) : Fp5Model :=
  ∑ j : Fin k,
    (∏ i : Fin k, if i.val < j.val then y i * (1 - z i) else 1) *
    ((1 - y j) * z j) *
    (∏ i : Fin k, if j.val < i.val then eqBitM (y i) (z i) else 1)

/-- Exact refinement of executable `Blake2b512Air.eqSucc` to `eqSuccM`. -/
theorem eqSucc_refines {y z : Array GoldilocksExt5} {k : ℕ}
    (hy : y.size = k) (hz : z.size = k) :
    GoldilocksExt5.toModel (eqSucc y z) =
      eqSuccM (Qrom.arrayToFinExt5 k y) (Qrom.arrayToFinExt5 k z) := by
  unfold eqSucc
  have hmin : min y.size z.size = k := by rw [hy, hz, min_self]
  rw [hmin]
  -- Helper for the inner suffix product `for i in [j+1:k]`
  let sufStep : GoldilocksExt5 → ℕ → GoldilocksExt5 := fun s i => s.mul (eqBit y[i]! z[i]!)
  have hsufRun : ∀ (j : ℕ), j < k →
      GoldilocksExt5.toModel
        ((forIn (m := Id) [j + 1:k] GoldilocksExt5.one
          (fun i s => pure (ForInStep.yield (sufStep s i)))).run) =
      ∏ i : Fin k, if j < i.val then eqBitM (Qrom.arrayToFinExt5 k y i) (Qrom.arrayToFinExt5 k z i) else 1 := by
    intro j hj
    rw [range_forIn_eq_list, list_forIn_id_yield_eq_foldl]
    have hfold : ∀ (n : ℕ) (hn : j + 1 + n ≤ k),
        GoldilocksExt5.toModel ((List.range' (j + 1) n).foldl sufStep GoldilocksExt5.one) =
        ∏ i : Fin k,
          if j < i.val ∧ i.val < j + 1 + n then
            eqBitM (Qrom.arrayToFinExt5 k y i) (Qrom.arrayToFinExt5 k z i) else 1 := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [List.range'_zero, List.foldl_nil, ext5_toModel_one]
        symm
        exact Finset.prod_eq_one fun i _ => by
          have hnot : ¬ (j < i.val ∧ i.val < j + 1 + 0) := by omega
          simp only [hnot, ↓reduceIte]
      | succ n ih =>
        intro hn
        rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
        dsimp only [sufStep]
        rw [ext5_toModel_mul, ih (by omega), eqBit_refines]
        let idx : Fin k := ⟨j + 1 + n, by omega⟩
        have hsplit : (∏ i : Fin k,
            if j < i.val ∧ i.val < j + 1 + (n + 1) then
              eqBitM (Qrom.arrayToFinExt5 k y i) (Qrom.arrayToFinExt5 k z i) else 1) =
            (∏ i : Fin k,
              if j < i.val ∧ i.val < j + 1 + n then
                eqBitM (Qrom.arrayToFinExt5 k y i) (Qrom.arrayToFinExt5 k z i) else 1) *
            eqBitM (Qrom.arrayToFinExt5 k y idx) (Qrom.arrayToFinExt5 k z idx) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx),
            ← Finset.mul_prod_erase _ (f := fun i : Fin k =>
              if j < i.val ∧ i.val < j + 1 + n then
                eqBitM (Qrom.arrayToFinExt5 k y i) (Qrom.arrayToFinExt5 k z i) else 1) (Finset.mem_univ idx)]
          have h1 : (if j < idx.val ∧ idx.val < j + 1 + (n + 1) then
              eqBitM (Qrom.arrayToFinExt5 k y idx) (Qrom.arrayToFinExt5 k z idx) else 1) =
              eqBitM (Qrom.arrayToFinExt5 k y idx) (Qrom.arrayToFinExt5 k z idx) :=
            ite_eq_left_iff.mpr fun h => absurd (by dsimp [idx]; omega) h
          have h2 : (if j < idx.val ∧ idx.val < j + 1 + n then
              eqBitM (Qrom.arrayToFinExt5 k y idx) (Qrom.arrayToFinExt5 k z idx) else 1) = 1 :=
            ite_eq_right_iff.mpr fun h => absurd h (by dsimp [idx]; omega)
          have hrest : (∏ i ∈ Finset.univ.erase idx,
              if j < i.val ∧ i.val < j + 1 + (n + 1) then
                eqBitM (Qrom.arrayToFinExt5 k y i) (Qrom.arrayToFinExt5 k z i) else 1) =
              ∏ i ∈ Finset.univ.erase idx,
              if j < i.val ∧ i.val < j + 1 + n then
                eqBitM (Qrom.arrayToFinExt5 k y i) (Qrom.arrayToFinExt5 k z i) else 1 := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i.val ≠ j + 1 + n := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hiff : (j < i.val ∧ i.val < j + 1 + (n + 1)) ↔ (j < i.val ∧ i.val < j + 1 + n) := by
              omega
            simp [hiff]
          rw [h1, h2, one_mul, hrest, mul_comm]
        rw [hsplit]
        rfl
    have hsub := hfold (k - (j + 1)) (by omega)
    rw [show j + 1 + (k - (j + 1)) = k by omega] at hsub
    rw [hsub]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := i.isLt
    simp [hi]
  -- Outer loop `for j in [0:k]`
  let outerStep : (GoldilocksExt5 × GoldilocksExt5) → ℕ → (GoldilocksExt5 × GoldilocksExt5) :=
    fun st j =>
      let yj := y[j]!
      let zj := z[j]!
      let suf := (forIn (m := Id) [j + 1:k] GoldilocksExt5.one
        (fun i s => pure (ForInStep.yield (sufStep s i)))).run
      let term := (st.2.mul ((GoldilocksExt5.one.sub yj).mul zj)).mul suf
      (st.1.add term, st.2.mul (yj.mul (GoldilocksExt5.one.sub zj)))
  have houterRun :
      (Id.run do
        let mut acc := GoldilocksExt5.zero
        let mut pref := GoldilocksExt5.one
        for j in [0:k] do
          let yj := y[j]!
          let zj := z[j]!
          let mut suf := GoldilocksExt5.one
          for i in [j + 1:k] do
            suf := suf.mul (eqBit y[i]! z[i]!)
          let term := (pref.mul ((GoldilocksExt5.one.sub yj).mul zj)).mul suf
          acc := acc.add term
          pref := pref.mul (yj.mul (GoldilocksExt5.one.sub zj))
        return acc) = ((List.range k).foldl outerStep (GoldilocksExt5.zero, GoldilocksExt5.one)).1 := by
    change ((forIn (m := Id) [0:k] (GoldilocksExt5.zero, GoldilocksExt5.one)
      (fun j st => pure (ForInStep.yield (outerStep st j)))).run).1 = _
    rw [range_zero_forIn_eq_list, list_forIn_id_yield_eq_foldl]
  rw [houterRun]
  have hinv : ∀ (n : ℕ) (hn : n ≤ k),
      let res := (List.range n).foldl outerStep (GoldilocksExt5.zero, GoldilocksExt5.one)
      GoldilocksExt5.toModel res.1 =
        (∑ j : Fin n,
          (∏ i : Fin k, if i.val < j.val then Qrom.arrayToFinExt5 k y i * (1 - Qrom.arrayToFinExt5 k z i) else 1) *
          ((1 - Qrom.arrayToFinExt5 k y ⟨j.val, by omega⟩) * Qrom.arrayToFinExt5 k z ⟨j.val, by omega⟩) *
          (∏ i : Fin k, if j.val < i.val then eqBitM (Qrom.arrayToFinExt5 k y i) (Qrom.arrayToFinExt5 k z i) else 1)) ∧
      GoldilocksExt5.toModel res.2 =
        ∏ i : Fin k, if i.val < n then Qrom.arrayToFinExt5 k y i * (1 - Qrom.arrayToFinExt5 k z i) else 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by simp [ext5_toModel_zero], ?_⟩
      simp [ext5_toModel_one]
    | succ n ih =>
      intro hn
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ⟨haccP, hprefP⟩ := ih (by omega)
      set stP := (List.range n).foldl outerStep (GoldilocksExt5.zero, GoldilocksExt5.one)
      dsimp only [outerStep]
      constructor
      · rw [ext5_toModel_add, haccP, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        refine congrArg (_ + ·) ?_
        rw [ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_sub,
          ext5_toModel_one, hprefP, hsufRun n (by omega)]
        rfl
      · rw [ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one, hprefP]
        let idx : Fin k := ⟨n, by omega⟩
        have hsplit : (∏ i : Fin k,
            if i.val < n + 1 then Qrom.arrayToFinExt5 k y i * (1 - Qrom.arrayToFinExt5 k z i) else 1) =
            (∏ i : Fin k,
              if i.val < n then Qrom.arrayToFinExt5 k y i * (1 - Qrom.arrayToFinExt5 k z i) else 1) *
            (Qrom.arrayToFinExt5 k y idx * (1 - Qrom.arrayToFinExt5 k z idx)) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx),
            ← Finset.mul_prod_erase _ (f := fun i : Fin k =>
              if i.val < n then Qrom.arrayToFinExt5 k y i * (1 - Qrom.arrayToFinExt5 k z i) else 1)
              (Finset.mem_univ idx)]
          have h1 : (if idx.val < n + 1 then Qrom.arrayToFinExt5 k y idx * (1 - Qrom.arrayToFinExt5 k z idx) else 1) =
              Qrom.arrayToFinExt5 k y idx * (1 - Qrom.arrayToFinExt5 k z idx) := by
            have hcond : idx.val < n + 1 := by dsimp [idx]; omega
            simp only [hcond, ↓reduceIte]
          have h2 : (if idx.val < n then Qrom.arrayToFinExt5 k y idx * (1 - Qrom.arrayToFinExt5 k z idx) else 1) = 1 := by
            have hcond : ¬ idx.val < n := by dsimp [idx]; omega
            simp only [hcond, ↓reduceIte]
          have hrest : (∏ i ∈ Finset.univ.erase idx,
              if i.val < n + 1 then Qrom.arrayToFinExt5 k y i * (1 - Qrom.arrayToFinExt5 k z i) else 1) =
              ∏ i ∈ Finset.univ.erase idx,
              if i.val < n then Qrom.arrayToFinExt5 k y i * (1 - Qrom.arrayToFinExt5 k z i) else 1 := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i.val ≠ n := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hiff : i.val < n + 1 ↔ i.val < n := by omega
            simp [hiff]
          rw [h1, h2, one_mul, hrest, mul_comm]
        rw [hsplit]; rfl
  exact (hinv k le_rfl).1

/-- `eqSuccM y z` is multilinear in `y` for any fixed `z`. -/
theorem eqSuccM_isMultilinear_left {k : ℕ} (z : Fin k → Fp5Model) :
    IsMultilinear (fun y : Fin k → Fp5Model => eqSuccM y z) := by
  intro y idx t
  unfold eqSuccM
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : idx.val < j.val
  · have hne : idx ≠ j := fun h => by subst h; omega
    have hng : ¬ j.val < idx.val := by omega
    have hpref : ∀ s : Fp5Model,
        (∏ i : Fin k, if i.val < j.val then Function.update y idx s i * (1 - z i) else 1) =
        (s * (1 - z idx)) *
          ∏ i ∈ Finset.univ.erase idx, if i.val < j.val then y i * (1 - z i) else 1 := fun s => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
      simp only [hlt, ↓reduceIte, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have hsuf : ∀ s : Fp5Model,
        (∏ i : Fin k, if j.val < i.val then eqBitM (Function.update y idx s i) (z i) else 1) =
        ∏ i : Fin k, if j.val < i.val then eqBitM (y i) (z i) else 1 := fun s => by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hij : j.val < i.val
      · have hnei : i ≠ idx := fun h => by subst h; omega
        simp [hij, Function.update_of_ne hnei]
      · simp [hij]
    simp only [hpref, hsuf, Function.update_of_ne hne.symm]
    ring
  · by_cases heq : idx = j
    · subst heq
      have hpref : ∀ s : Fp5Model,
          (∏ i : Fin k, if i.val < idx.val then Function.update y idx s i * (1 - z i) else 1) =
          ∏ i : Fin k, if i.val < idx.val then y i * (1 - z i) else 1 := fun s => by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hij : i.val < idx.val
        · have hnei : i ≠ idx := fun h => by subst h; omega
          simp [hij, Function.update_of_ne hnei]
        · simp [hij]
      have hsuf : ∀ s : Fp5Model,
          (∏ i : Fin k, if idx.val < i.val then eqBitM (Function.update y idx s i) (z i) else 1) =
          ∏ i : Fin k, if idx.val < i.val then eqBitM (y i) (z i) else 1 := fun s => by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hij : idx.val < i.val
        · have hnei : i ≠ idx := fun h => by subst h; omega
          simp [hij, Function.update_of_ne hnei]
        · simp [hij]
      simp only [hpref, hsuf, Function.update_self]
      ring
    · have hgt : j.val < idx.val := by
        have : idx.val ≠ j.val := fun h => heq (Fin.ext h)
        omega
      have hpref : ∀ s : Fp5Model,
          (∏ i : Fin k, if i.val < j.val then Function.update y idx s i * (1 - z i) else 1) =
          ∏ i : Fin k, if i.val < j.val then y i * (1 - z i) else 1 := fun s => by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hij : i.val < j.val
        · have hnei : i ≠ idx := fun h => by subst h; omega
          simp [hij, Function.update_of_ne hnei]
        · simp [hij]
      have hsuf : ∀ s : Fp5Model,
          (∏ i : Fin k, if j.val < i.val then eqBitM (Function.update y idx s i) (z i) else 1) =
          eqBitM s (z idx) *
            ∏ i ∈ Finset.univ.erase idx, if j.val < i.val then eqBitM (y i) (z i) else 1 := fun s => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
        simp only [hgt, ↓reduceIte, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      simp only [hpref, hsuf, Function.update_of_ne (Ne.symm heq)]
      unfold eqBitM
      ring

/-- `eqSuccM y z` is multilinear in `z` for any fixed `y`. -/
theorem eqSuccM_isMultilinear_right {k : ℕ} (y : Fin k → Fp5Model) :
    IsMultilinear (fun z : Fin k → Fp5Model => eqSuccM y z) := by
  intro z idx t
  unfold eqSuccM
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : idx.val < j.val
  · have hne : idx ≠ j := fun h => by subst h; omega
    have hpref : ∀ s : Fp5Model,
        (∏ i : Fin k, if i.val < j.val then y i * (1 - Function.update z idx s i) else 1) =
        (y idx * (1 - s)) *
          ∏ i ∈ Finset.univ.erase idx, if i.val < j.val then y i * (1 - z i) else 1 := fun s => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
      simp only [hlt, ↓reduceIte, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have hsuf : ∀ s : Fp5Model,
        (∏ i : Fin k, if j.val < i.val then eqBitM (y i) (Function.update z idx s i) else 1) =
        ∏ i : Fin k, if j.val < i.val then eqBitM (y i) (z i) else 1 := fun s => by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hij : j.val < i.val
      · have hnei : i ≠ idx := fun h => by subst h; omega
        simp [hij, Function.update_of_ne hnei]
      · simp [hij]
    simp only [hpref, hsuf, Function.update_of_ne hne.symm]
    ring
  · by_cases heq : idx = j
    · subst heq
      have hpref : ∀ s : Fp5Model,
          (∏ i : Fin k, if i.val < idx.val then y i * (1 - Function.update z idx s i) else 1) =
          ∏ i : Fin k, if i.val < idx.val then y i * (1 - z i) else 1 := fun s => by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hij : i.val < idx.val
        · have hnei : i ≠ idx := fun h => by subst h; omega
          simp [hij, Function.update_of_ne hnei]
        · simp [hij]
      have hsuf : ∀ s : Fp5Model,
          (∏ i : Fin k, if idx.val < i.val then eqBitM (y i) (Function.update z idx s i) else 1) =
          ∏ i : Fin k, if idx.val < i.val then eqBitM (y i) (z i) else 1 := fun s => by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hij : idx.val < i.val
        · have hnei : i ≠ idx := fun h => by subst h; omega
          simp [hij, Function.update_of_ne hnei]
        · simp [hij]
      simp only [hpref, hsuf, Function.update_self]
      ring
    · have hgt : j.val < idx.val := by
        have : idx.val ≠ j.val := fun h => heq (Fin.ext h)
        omega
      have hpref : ∀ s : Fp5Model,
          (∏ i : Fin k, if i.val < j.val then y i * (1 - Function.update z idx s i) else 1) =
          ∏ i : Fin k, if i.val < j.val then y i * (1 - z i) else 1 := fun s => by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hij : i.val < j.val
        · have hnei : i ≠ idx := fun h => by subst h; omega
          simp [hij, Function.update_of_ne hnei]
        · simp [hij]
      have hsuf : ∀ s : Fp5Model,
          (∏ i : Fin k, if j.val < i.val then eqBitM (y i) (Function.update z idx s i) else 1) =
          eqBitM (y idx) s *
            ∏ i ∈ Finset.univ.erase idx, if j.val < i.val then eqBitM (y i) (z i) else 1 := fun s => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
        simp only [hgt, ↓reduceIte, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      simp only [hpref, hsuf, Function.update_of_ne (Ne.symm heq)]
      unfold eqBitM
      ring

/-- Exact Boolean indicator semantics of `eqSuccM`:
`eqSuccM (bitF ∘ y) (bitF ∘ z) = 1` iff `natOfBits z = natOfBits y + 1` (and `0` otherwise,
in particular `0` when `z = 0` — blocking wrap-around!). -/
theorem eqSuccM_bool {k : ℕ} (y z : Fin k → Bool) :
    eqSuccM (fun i => bitF (y i)) (fun i => bitF (z i)) =
      if natOfBits z = natOfBits y + 1 then 1 else 0 := by
  let term (j : Fin k) : Fp5Model :=
    (∏ i : Fin k, if i.val < j.val then bitF (F := Fp5Model) (y i) * (1 - bitF (F := Fp5Model) (z i)) else 1) *
    ((1 - bitF (F := Fp5Model) (y j)) * bitF (F := Fp5Model) (z j)) *
    (∏ i : Fin k, if j.val < i.val then eqBitM (bitF (F := Fp5Model) (y i)) (bitF (F := Fp5Model) (z i)) else 1)
  have htermVal : ∀ j : Fin k,
      term j =
        if (∀ i : Fin k, i.val < j.val → y i = true ∧ z i = false) ∧
           (y j = false ∧ z j = true) ∧
           (∀ i : Fin k, j.val < i.val → y i = z i)
        then (1 : Fp5Model) else 0 := fun j => by
    dsimp only [term]
    by_cases hcond :
        (∀ i : Fin k, i.val < j.val → y i = true ∧ z i = false) ∧
        (y j = false ∧ z j = true) ∧
        (∀ i : Fin k, j.val < i.val → y i = z i)
    · rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
      have hp1 : (∏ i : Fin k, if i.val < j.val then bitF (F := Fp5Model) (y i) * (1 - bitF (F := Fp5Model) (z i)) else 1) = 1 :=
        Finset.prod_eq_one fun i _ => by
          by_cases hij : i.val < j.val
          · obtain ⟨hyi, hzi⟩ := hcond.1 i hij
            simp [hij, hyi, hzi, bitF]
          · simp [hij]
      have hp2 : (1 - bitF (F := Fp5Model) (y j)) * bitF (F := Fp5Model) (z j) = 1 := by
        simp [hcond.2.1.1, hcond.2.1.2, bitF]
      have hp3 : (∏ i : Fin k, if j.val < i.val then eqBitM (bitF (F := Fp5Model) (y i)) (bitF (F := Fp5Model) (z i)) else 1) = 1 :=
        Finset.prod_eq_one fun i _ => by
          by_cases hij : j.val < i.val
          · simp [hij, eqBitM_bool, hcond.2.2 i hij]
          · simp [hij]
      rw [hp1, hp2, hp3]; ring
    · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
      by_cases hmid : y j = false ∧ z j = true
      · by_cases hpre : ∀ i : Fin k, i.val < j.val → y i = true ∧ z i = false
        · have hsuf : ¬ ∀ i : Fin k, j.val < i.val → y i = z i := fun hs =>
            hcond ⟨hpre, hmid, hs⟩
          push Not at hsuf
          obtain ⟨i, hij, hne⟩ := hsuf
          have hz : (∏ i' : Fin k, if j.val < i'.val then eqBitM (bitF (F := Fp5Model) (y i')) (bitF (F := Fp5Model) (z i')) else 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij, eqBitM_bool, hne])
          rw [hz, mul_zero]
        · push Not at hpre
          obtain ⟨i, hij, hbad⟩ := hpre
          have hz : (∏ i' : Fin k, if i'.val < j.val then bitF (F := Fp5Model) (y i') * (1 - bitF (F := Fp5Model) (z i')) else 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by
              simp only [hij, ↓reduceIte]
              cases hyi : y i <;> cases hzi : z i <;> simp_all [bitF])
          rw [hz, zero_mul, zero_mul]
      · have hz : (1 - bitF (F := Fp5Model) (y j)) * bitF (F := Fp5Model) (z j) = 0 := by
          cases hyj : y j <;> cases hzj : z j <;> simp_all [bitF]
        rw [hz, mul_zero, zero_mul]
  -- Carrying characterization of binary `+ 1`:
  have hcarry : ∀ (z0 : Fin k → Bool) (j : Fin k),
      ((∀ i : Fin k, i.val < j.val → y i = true ∧ z0 i = false) ∧
       (y j = false ∧ z0 j = true) ∧
       (∀ i : Fin k, j.val < i.val → y i = z0 i)) →
      natOfBits z0 = natOfBits y + 1 := by
    intro z0 j ⟨hpre, ⟨hyj, hzj⟩, hsuf⟩
    rw [natOfBits_eq_sum z0, natOfBits_eq_sum y]
    have hsplit : ∀ (f : Fin k → ℕ),
        (∑ i : Fin k, f i) =
          (∑ i : Fin k, if i.val < j.val then f i else 0) + f j +
          (∑ i : Fin k, if j.val < i.val then f i else 0) := fun f => by
      have htri : ∀ i : Fin k,
          f i = (if i.val < j.val then f i else 0) +
                (if i = j then f j else 0) +
                (if j.val < i.val then f i else 0) := fun i => by
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · have hne : i ≠ j := fun h => by subst h; omega
          simp [hlt, hne, show ¬ j.val < i.val by omega]
        · have hij : i = j := Fin.ext heq
          subst hij; simp
        · have hne : i ≠ j := fun h => by subst h; omega
          simp [hgt, hne, show ¬ i.val < j.val by omega]
      conv_lhs => arg 2; ext i; rw [htri i]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit (fun i => if z0 i then 2 ^ i.val else 0),
        hsplit (fun i => if y i then 2 ^ i.val else 0)]
    have hzPre : (∑ i : Fin k, if i.val < j.val then if z0 i then 2 ^ i.val else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        by_cases hij : i.val < j.val
        · simp [hij, (hpre i hij).2]
        · simp [hij]
    have hyPre : (∑ i : Fin k, if i.val < j.val then if y i then 2 ^ i.val else 0 else 0) = 2 ^ j.val - 1 := by
      have hsumPow : ∀ (m : ℕ) (hm : m ≤ k),
          (∑ i : Fin k, if i.val < m then 2 ^ i.val else 0) = 2 ^ m - 1 := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          let idx : Fin k := ⟨m, by omega⟩
          have hstep : ∀ i : Fin k,
              (if i.val < m + 1 then 2 ^ i.val else 0) =
              (if i.val < m then 2 ^ i.val else 0) + (if i = idx then 2 ^ m else 0) := fun i => by
            by_cases h1 : i.val < m
            · have hne : i ≠ idx := fun h => by subst h; dsimp [idx] at h1; omega
              simp [h1, show i.val < m + 1 by omega, hne]
            · by_cases h2 : i = idx
              · subst h2; dsimp [idx]; simp
              · have h3 : ¬ i.val < m + 1 := by
                  have : i.val ≠ m := fun h => h2 (Fin.ext h); omega
                simp [h1, h2, h3]
          conv_lhs => arg 2; ext i; rw [hstep i]
          rw [Finset.sum_add_distrib, ihm (by omega), Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [Nat.pow_succ]; omega
      rw [← hsumPow j.val (Nat.le_of_lt j.isLt)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i.val < j.val
      · simp [hij, (hpre i hij).1]
      · simp [hij]
    have hSufEq : (∑ i : Fin k, if j.val < i.val then if z0 i then 2 ^ i.val else 0 else 0) =
        ∑ i : Fin k, if j.val < i.val then if y i then 2 ^ i.val else 0 else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases hij : j.val < i.val
        · simp [hij, hsuf i hij]
        · simp [hij]
    rw [hzPre, hyPre, hSufEq, hyj, hzj]
    have hpow1 : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow
    simp only [↓reduceIte, Bool.false_eq_true, zero_add]
    omega
  change ∑ j : Fin k, term j = _
  by_cases hsucc : natOfBits z = natOfBits y + 1
  · simp only [hsucc, ↓reduceIte]
    -- Since `natOfBits y + 1 = natOfBits z < 2^k`, there exists a lowest bit `j` where `y j = false`.
    have hylt : natOfBits y + 1 < 2 ^ k := hsucc ▸ natOfBits_lt z
    have hex0 : ∃ j : Fin k, y j = false := by
      by_contra hall
      push Not at hall
      have hallT : ∀ i : Fin k, y i = true := fun i => Bool.eq_true_of_not_eq_false (hall i)
      have hyMax : natOfBits y = 2 ^ k - 1 := by
        rw [natOfBits_eq_sum]
        have hsumPow : ∀ (m : ℕ), (∑ i : Fin m, 2 ^ i.val) = 2 ^ m - 1 := fun m => by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ihm, Nat.pow_succ]
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            omega
        simpa [hallT] using hsumPow k
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    -- Let `j0` be the least index with `y j0 = false`
    have hexNat : ∃ n : ℕ, ∃ hn : n < k, y ⟨n, hn⟩ = false := by
      rcases hex0 with ⟨j, hj⟩; exact ⟨j.val, j.isLt, hj⟩
    classical
    let n0 := Nat.find hexNat
    have hn0Spec := Nat.find_spec hexNat
    obtain ⟨hn0Lt, hy0⟩ := hn0Spec
    let j0 : Fin k := ⟨n0, hn0Lt⟩
    have hpre0 : ∀ i : Fin k, i.val < j0.val → y i = true := fun i hi => by
      by_contra hnt
      have hf : y i = false := Bool.eq_false_iff.mpr hnt
      exact Nat.find_min hexNat hi ⟨i.isLt, hf⟩
    -- Build candidate `z'` with carry stopping at `j0` and prove `z = z'`!
    let z' : Fin k → Bool := fun i =>
      if i.val < j0.val then false
      else if i = j0 then true
      else y i
    have hz'cond : (∀ i : Fin k, i.val < j0.val → y i = true ∧ z' i = false) ∧
        (y j0 = false ∧ z' j0 = true) ∧
        (∀ i : Fin k, j0.val < i.val → y i = z' i) := by
      refine ⟨fun i hi => ⟨hpre0 i hi, by simp only [z', hi, ↓reduceIte]⟩,
        ⟨hy0, by simp only [z', lt_irrefl, ↓reduceIte]⟩, fun i hi => ?_⟩
      have hne : i ≠ j0 := fun h => by subst h; omega
      have hnl : ¬ i.val < j0.val := by omega
      simp only [z', hnl, hne, ↓reduceIte]
    have hz'Eq : natOfBits z' = natOfBits y + 1 := hcarry z' j0 hz'cond
    have hzEq : z = z' := natOfBits_injective (hsucc.trans hz'Eq.symm)
    subst hzEq
    rw [Finset.sum_eq_single j0]
    · rw [htermVal j0, ite_eq_left_iff.mpr fun h => absurd hz'cond h]
    · intro j _ hne
      rw [htermVal j]
      have hbad : ¬ ((∀ i : Fin k, i.val < j.val → y i = true ∧ z' i = false) ∧
          (y j = false ∧ z' j = true) ∧ (∀ i : Fin k, j.val < i.val → y i = z' i)) := by
        intro hc
        rcases lt_trichotomy j.val j0.val with hlt | heq | hgt
        · exact Bool.noConfusion ((hpre0 j hlt).symm.trans hc.2.1.1)
        · exact hne (Fin.ext heq)
        · exact Bool.noConfusion (hy0.symm.trans (hc.1 j0 hgt).1)
      rw [ite_eq_right_iff.mpr fun h => absurd h hbad]
    · intro h; exact absurd (Finset.mem_univ j0) h
  · simp only [hsucc, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ => by
      rw [htermVal j]
      have hbad : ¬ ((∀ i : Fin k, i.val < j.val → y i = true ∧ z i = false) ∧
          (y j = false ∧ z j = true) ∧ (∀ i : Fin k, j.val < i.val → y i = z i)) := fun hc =>
        hsucc (hcarry z j hc)
      rw [ite_eq_right_iff.mpr fun h => absurd h hbad]

/-- `Fp5Model` lane-equality and rotation kernels matching `Blake2b512Air.{eqLane, rotP1, rotM1}`. -/
def eqLaneM (L : Fin 4) (x0 x1 : Fp5Model) : Fp5Model :=
  (if L.val % 2 = 1 then x0 else 1 - x0) * (if L.val / 2 = 1 then x1 else 1 - x1)

def rotP1M (z0 z1 y0 y1 : Fp5Model) : Fp5Model :=
  eqLaneM 0 z0 z1 * eqLaneM 1 y0 y1 +
  eqLaneM 1 z0 z1 * eqLaneM 2 y0 y1 +
  eqLaneM 2 z0 z1 * eqLaneM 3 y0 y1 +
  eqLaneM 3 z0 z1 * eqLaneM 0 y0 y1

def rotM1M (z0 z1 y0 y1 : Fp5Model) : Fp5Model :=
  eqLaneM 0 z0 z1 * eqLaneM 3 y0 y1 +
  eqLaneM 1 z0 z1 * eqLaneM 0 y0 y1 +
  eqLaneM 2 z0 z1 * eqLaneM 1 y0 y1 +
  eqLaneM 3 z0 z1 * eqLaneM 2 y0 y1

theorem eqLane_refines (L : Fin 4) (x0 x1 : GoldilocksExt5) :
    GoldilocksExt5.toModel (eqLane L x0 x1) =
      eqLaneM L (GoldilocksExt5.toModel x0) (GoldilocksExt5.toModel x1) := by
  fin_cases L <;>
    simp [eqLane, eqLaneM, GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub,
      GoldilocksExt5.toModel_one]

theorem rotP1_refines (z0 z1 y0 y1 : GoldilocksExt5) :
    GoldilocksExt5.toModel (rotP1 z0 z1 y0 y1) =
      rotP1M (GoldilocksExt5.toModel z0) (GoldilocksExt5.toModel z1)
             (GoldilocksExt5.toModel y0) (GoldilocksExt5.toModel y1) := by
  unfold rotP1 rotP1M
  simp only [ext5_toModel_add, ext5_toModel_mul, eqLane_refines]
  rfl

theorem rotM1_refines (z0 z1 y0 y1 : GoldilocksExt5) :
    GoldilocksExt5.toModel (rotM1 z0 z1 y0 y1) =
      rotM1M (GoldilocksExt5.toModel z0) (GoldilocksExt5.toModel z1)
             (GoldilocksExt5.toModel y0) (GoldilocksExt5.toModel y1) := by
  unfold rotM1 rotM1M
  simp only [ext5_toModel_add, ext5_toModel_mul, eqLane_refines]
  rfl

theorem rotP1M_bool (z0 z1 y0 y1 : Bool) :
    rotP1M (bitF z0) (bitF z1) (bitF y0) (bitF y1) =
      if (y0.toNat + 2 * y1.toNat) = (z0.toNat + 2 * z1.toNat + 1) % 4 then 1 else 0 := by
  cases z0 <;> cases z1 <;> cases y0 <;> cases y1 <;>
    simp [rotP1M, eqLaneM, bitF]

theorem rotM1M_bool (z0 z1 y0 y1 : Bool) :
    rotM1M (bitF z0) (bitF z1) (bitF y0) (bitF y1) =
      if (y0.toNat + 2 * y1.toNat) = (z0.toNat + 2 * z1.toNat + 3) % 4 then 1 else 0 := by
  cases z0 <;> cases z1 <;> cases y0 <;> cases y1 <;>
    simp [rotM1M, eqLaneM, bitF]

/-- `Fp5Model` multilinear routing kernels `eqPiAM..eqPiDM` (`mHi ≥ 3`). -/
def eqPiAM {mHi : ℕ} (hm : 3 ≤ mHi) (zHi yHi : Fin mHi → Fp5Model) : Fp5Model :=
  eqBitM (zHi ⟨0, by omega⟩) (yHi ⟨0, by omega⟩) *
  eqBitM (zHi ⟨1, by omega⟩) (yHi ⟨1, by omega⟩) *
  eqSuccM (fun i : Fin (mHi - 2) => yHi ⟨i.val + 2, by omega⟩)
          (fun i : Fin (mHi - 2) => zHi ⟨i.val + 2, by omega⟩)

def eqPiCM {mHi : ℕ} (hm : 3 ≤ mHi) (zHi yHi : Fin mHi → Fp5Model) : Fp5Model :=
  eqBitM (zHi ⟨0, by omega⟩) (yHi ⟨0, by omega⟩) *
  eqBitM (1 - zHi ⟨1, by omega⟩) (yHi ⟨1, by omega⟩) *
  eqSuccM (fun i : Fin (mHi - 2) => yHi ⟨i.val + 2, by omega⟩)
          (fun i : Fin (mHi - 2) => zHi ⟨i.val + 2, by omega⟩)

def eqPiBM {mHi : ℕ} (hm : 3 ≤ mHi) (zHi yHi : Fin mHi → Fp5Model) : Fp5Model :=
  let z0 := zHi ⟨0, by omega⟩; let z1 := zHi ⟨1, by omega⟩; let zh0 := zHi ⟨2, by omega⟩
  let y0 := yHi ⟨0, by omega⟩; let y1 := yHi ⟨1, by omega⟩; let yh0 := yHi ⟨2, by omega⟩
  let zRest : Fin (mHi - 3) → Fp5Model := fun i => zHi ⟨i.val + 3, by omega⟩
  let yRest : Fin (mHi - 3) → Fp5Model := fun i => yHi ⟨i.val + 3, by omega⟩
  ((1 - zh0) * yh0 * eqSuccM yRest zRest) * rotP1M z0 z1 y0 y1 +
  (zh0 * (1 - yh0) * eqPoly zRest yRest) * rotM1M z0 z1 y0 y1

def eqPiDM {mHi : ℕ} (hm : 3 ≤ mHi) (zHi yHi : Fin mHi → Fp5Model) : Fp5Model :=
  let z0 := zHi ⟨0, by omega⟩; let z1 := zHi ⟨1, by omega⟩; let zh0 := zHi ⟨2, by omega⟩
  let y0 := yHi ⟨0, by omega⟩; let y1 := yHi ⟨1, by omega⟩; let yh0 := yHi ⟨2, by omega⟩
  let zRest : Fin (mHi - 3) → Fp5Model := fun i => zHi ⟨i.val + 3, by omega⟩
  let yRest : Fin (mHi - 3) → Fp5Model := fun i => yHi ⟨i.val + 3, by omega⟩
  ((1 - zh0) * yh0 * eqSuccM yRest zRest) * rotM1M z0 z1 y0 y1 +
  (zh0 * (1 - yh0) * eqPoly zRest yRest) * rotP1M z0 z1 y0 y1

private theorem arrayToFinExt5_extract_sub (a : Array GoldilocksExt5) (s mHi : ℕ)
    (hs : s ≤ mHi) (hsz : a.size = mHi) :
    Qrom.arrayToFinExt5 (mHi - s) (a.extract s a.size) =
      fun i : Fin (mHi - s) => Qrom.arrayToFinExt5 mHi a ⟨i.val + s, by omega⟩ := by
  funext i
  unfold Qrom.arrayToFinExt5
  have h1 : i.val < (a.extract s a.size).size := by simp [Array.size_extract, hsz]
  have h2 : i.val + s < a.size := by omega
  rw [getElem!_pos (a.extract s a.size) i.val h1, getElem!_pos a (i.val + s) h2, Array.getElem_extract]
  have hcomm : s + i.val = i.val + s := Nat.add_comm s i.val
  simp only [hcomm]

theorem eqPiA_refines {mHi : ℕ} (hm : 3 ≤ mHi) {zHi yHi : Array GoldilocksExt5}
    (hz : zHi.size = mHi) (hy : yHi.size = mHi) :
    GoldilocksExt5.toModel (eqPiA zHi yHi) =
      eqPiAM hm (Qrom.arrayToFinExt5 mHi zHi) (Qrom.arrayToFinExt5 mHi yHi) := by
  unfold eqPiA eqPiAM
  have hcond : (zHi.size < 3 || yHi.size != zHi.size) = false := by simp [hz, hy]; omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [ext5_toModel_mul, ext5_toModel_mul, eqBit_refines, eqBit_refines,
    eqSucc_refines (k := mHi - 2) (by simp [Array.size_extract, hy]) (by simp [Array.size_extract, hz]),
    arrayToFinExt5_extract_sub yHi 2 mHi (by omega) hy,
    arrayToFinExt5_extract_sub zHi 2 mHi (by omega) hz]
  rfl

theorem eqPiC_refines {mHi : ℕ} (hm : 3 ≤ mHi) {zHi yHi : Array GoldilocksExt5}
    (hz : zHi.size = mHi) (hy : yHi.size = mHi) :
    GoldilocksExt5.toModel (eqPiC zHi yHi) =
      eqPiCM hm (Qrom.arrayToFinExt5 mHi zHi) (Qrom.arrayToFinExt5 mHi yHi) := by
  unfold eqPiC eqPiCM
  have hcond : (zHi.size < 3 || yHi.size != zHi.size) = false := by simp [hz, hy]; omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [ext5_toModel_mul, ext5_toModel_mul, eqBit_refines, eqBit_refines,
    ext5_toModel_sub, ext5_toModel_one,
    eqSucc_refines (k := mHi - 2) (by simp [Array.size_extract, hy]) (by simp [Array.size_extract, hz]),
    arrayToFinExt5_extract_sub yHi 2 mHi (by omega) hy,
    arrayToFinExt5_extract_sub zHi 2 mHi (by omega) hz]
  rfl

private theorem eqEval_getD_refines {k : ℕ} {x y : Array GoldilocksExt5}
    (hx : x.size = k) (hy : y.size = k) :
    GoldilocksExt5.toModel ((Cryptix.CertiWHIR.eqEval x y).getD GoldilocksExt5.zero) =
      eqPoly (Qrom.arrayToFinExt5 k x) (Qrom.arrayToFinExt5 k y) := by
  have hne : (x.size != y.size) = false := by simp [hx, hy]
  unfold Cryptix.CertiWHIR.eqEval
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
  have hsome : Cryptix.CertiWHIR.eqEval x y = some (Id.run do
      let mut acc := GoldilocksExt5.one
      for i in [0:x.size] do
        let xi := x[i]!
        let yi := y[i]!
        let term := ((GoldilocksExt5.one.sub xi).mul (GoldilocksExt5.one.sub yi)).add (xi.mul yi)
        acc := acc.mul term
      return acc) := by
    unfold Cryptix.CertiWHIR.eqEval; simp [hne]
  obtain ⟨_, href⟩ := eqEval_refines hsome
  rw [href]
  unfold eqPoly
  rw [← Equiv.prod_comp (finCongr hx.symm)]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Qrom.arrayToFinExt5
  simp [getElem!_pos x i.val (by omega), getElem!_pos y i.val (by omega)]

theorem eqPiB_refines {mHi : ℕ} (hm : 3 ≤ mHi) {zHi yHi : Array GoldilocksExt5}
    (hz : zHi.size = mHi) (hy : yHi.size = mHi) :
    GoldilocksExt5.toModel (eqPiB zHi yHi) =
      eqPiBM hm (Qrom.arrayToFinExt5 mHi zHi) (Qrom.arrayToFinExt5 mHi yHi) := by
  unfold eqPiB eqPiBM
  have hcond : (zHi.size < 3 || yHi.size != zHi.size) = false := by simp [hz, hy]; omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  have hszZ : (zHi.extract 3 zHi.size).size = mHi - 3 := by simp [Array.size_extract, hz]
  have hszY : (yHi.extract 3 yHi.size).size = mHi - 3 := by simp [Array.size_extract, hy]
  rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_mul,
    ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_sub, ext5_toModel_one,
    rotP1_refines, rotM1_refines, eqSucc_refines hszY hszZ, eqEval_getD_refines hszZ hszY,
    arrayToFinExt5_extract_sub yHi 3 mHi (by omega) hy,
    arrayToFinExt5_extract_sub zHi 3 mHi (by omega) hz]
  rfl

theorem eqPiD_refines {mHi : ℕ} (hm : 3 ≤ mHi) {zHi yHi : Array GoldilocksExt5}
    (hz : zHi.size = mHi) (hy : yHi.size = mHi) :
    GoldilocksExt5.toModel (eqPiD zHi yHi) =
      eqPiDM hm (Qrom.arrayToFinExt5 mHi zHi) (Qrom.arrayToFinExt5 mHi yHi) := by
  unfold eqPiD eqPiDM
  have hcond : (zHi.size < 3 || yHi.size != zHi.size) = false := by simp [hz, hy]; omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  have hszZ : (zHi.extract 3 zHi.size).size = mHi - 3 := by simp [Array.size_extract, hz]
  have hszY : (yHi.extract 3 yHi.size).size = mHi - 3 := by simp [Array.size_extract, hy]
  rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_mul,
    ext5_toModel_mul, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_sub, ext5_toModel_one,
    rotP1_refines, rotM1_refines, eqSucc_refines hszY hszZ, eqEval_getD_refines hszZ hszY,
    arrayToFinExt5_extract_sub yHi 3 mHi (by omega) hy,
    arrayToFinExt5_extract_sub zHi 3 mHi (by omega) hz]
  rfl

/-! ### Multilinearity & Exact Routing Indicator Semantics of `eqPiAM..eqPiDM` -/

private theorem isMultilinear_shift_tail {k s : ℕ} (hs : s ≤ k)
    {F : (Fin (k - s) → Fp5Model) → Fp5Model} (hF : IsMultilinear F) :
    IsMultilinear (fun x : Fin k → Fp5Model => F (fun i : Fin (k - s) => x ⟨i.val + s, by omega⟩)) := by
  intro x j t
  dsimp only
  by_cases hj : s ≤ j.val
  · let j' : Fin (k - s) := ⟨j.val - s, by omega⟩
    have hupd : ∀ u : Fp5Model,
        (fun i : Fin (k - s) => Function.update x j u ⟨i.val + s, by omega⟩) =
        Function.update (fun i : Fin (k - s) => x ⟨i.val + s, by omega⟩) j' u := fun u => by
      funext i
      by_cases hi : i = j'
      · subst hi
        have hidx : (⟨j'.val + s, by have := j'.isLt; omega⟩ : Fin k) = j := Fin.ext (by dsimp [j']; omega)
        simp [hidx]
      · have hne : (⟨i.val + s, by omega⟩ : Fin k) ≠ j := fun h =>
          hi (Fin.ext (by have := congrArg Fin.val h; dsimp [j'] at *; omega))
        simp [Function.update_of_ne hi, Function.update_of_ne hne]
    rw [hupd t, hupd 0, hupd 1]
    exact hF _ j' t
  · have hno : ∀ u : Fp5Model,
        (fun i : Fin (k - s) => Function.update x j u ⟨i.val + s, by omega⟩) =
        (fun i : Fin (k - s) => x ⟨i.val + s, by omega⟩) := fun u => by
      funext i
      have hne : (⟨i.val + s, by omega⟩ : Fin k) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      exact Function.update_of_ne hne u x
    rw [hno t, hno 0, hno 1]; ring

private theorem isMultilinear_disjoint_mul {n : ℕ} {S : Finset (Fin n)}
    {F G : (Fin n → Fp5Model) → Fp5Model}
    (hF : IsMultilinear F) (hG : IsMultilinear G)
    (hFdep : ∀ x j u, j ∉ S → F (Function.update x j u) = F x)
    (hGdep : ∀ x j u, j ∈ S → G (Function.update x j u) = G x) :
    IsMultilinear (fun x => F x * G x) := by
  intro x j t
  dsimp only
  by_cases hj : j ∈ S
  · rw [hGdep x j t hj, hGdep x j 0 hj, hGdep x j 1 hj, hF x j t]; ring
  · rw [hFdep x j t hj, hFdep x j 0 hj, hFdep x j 1 hj, hG x j t]; ring

theorem eqPiAM_isMultilinear_left {mHi : ℕ} (hm : 3 ≤ mHi) (yHi : Fin mHi → Fp5Model) :
    IsMultilinear (fun zHi => eqPiAM hm zHi yHi) := by
  let S01 : Finset (Fin mHi) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hL : IsMultilinear (fun zHi : Fin mHi → Fp5Model =>
      eqBitM (zHi ⟨0, by omega⟩) (yHi ⟨0, by omega⟩) *
      eqBitM (zHi ⟨1, by omega⟩) (yHi ⟨1, by omega⟩)) := by
    intro z j t
    dsimp only
    by_cases h0 : j = ⟨0, by omega⟩
    · subst h0
      have hne : (⟨1, by omega⟩ : Fin mHi) ≠ ⟨0, by omega⟩ := by intro h; cases h
      simp only [Function.update_self, Function.update_of_ne hne, eqBitM]; ring
    · by_cases h1 : j = ⟨1, by omega⟩
      · subst h1
        have hne : (⟨0, by omega⟩ : Fin mHi) ≠ ⟨1, by omega⟩ := by intro h; cases h
        simp only [Function.update_self, Function.update_of_ne hne, eqBitM]; ring
      · simp only [Function.update_of_ne (Ne.symm h0), Function.update_of_ne (Ne.symm h1)]; ring
  refine isMultilinear_disjoint_mul (S := S01) hL
    (isMultilinear_shift_tail (s := 2) (by omega) (eqSuccM_isMultilinear_right _)) ?_ ?_
  · intro x j u hj
    simp only [S01, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [Function.update_of_ne (Ne.symm hj.1), Function.update_of_ne (Ne.symm hj.2)]
  · intro x j u hj
    simp only [S01, Finset.mem_insert, Finset.mem_singleton] at hj
    congr 1; funext i
    have hne : (⟨i.val + 2, by omega⟩ : Fin mHi) ≠ j := by
      rcases hj with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
    exact Function.update_of_ne hne u x

theorem eqPiAM_isMultilinear_right {mHi : ℕ} (hm : 3 ≤ mHi) (zHi : Fin mHi → Fp5Model) :
    IsMultilinear (fun yHi => eqPiAM hm zHi yHi) := by
  let S01 : Finset (Fin mHi) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hL : IsMultilinear (fun yHi : Fin mHi → Fp5Model =>
      eqBitM (zHi ⟨0, by omega⟩) (yHi ⟨0, by omega⟩) *
      eqBitM (zHi ⟨1, by omega⟩) (yHi ⟨1, by omega⟩)) := by
    intro y j t
    dsimp only
    by_cases h0 : j = ⟨0, by omega⟩
    · subst h0
      have hne : (⟨1, by omega⟩ : Fin mHi) ≠ ⟨0, by omega⟩ := by intro h; cases h
      simp only [Function.update_self, Function.update_of_ne hne, eqBitM]; ring
    · by_cases h1 : j = ⟨1, by omega⟩
      · subst h1
        have hne : (⟨0, by omega⟩ : Fin mHi) ≠ ⟨1, by omega⟩ := by intro h; cases h
        simp only [Function.update_self, Function.update_of_ne hne, eqBitM]; ring
      · simp only [Function.update_of_ne (Ne.symm h0), Function.update_of_ne (Ne.symm h1)]; ring
  refine isMultilinear_disjoint_mul (S := S01) hL
    (isMultilinear_shift_tail (s := 2) (by omega) (eqSuccM_isMultilinear_left _)) ?_ ?_
  · intro x j u hj
    simp only [S01, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [Function.update_of_ne (Ne.symm hj.1), Function.update_of_ne (Ne.symm hj.2)]
  · intro x j u hj
    simp only [S01, Finset.mem_insert, Finset.mem_singleton] at hj
    congr 1; funext i
    have hne : (⟨i.val + 2, by omega⟩ : Fin mHi) ≠ j := by
      rcases hj with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
    exact Function.update_of_ne hne u x

theorem eqPiCM_isMultilinear_left {mHi : ℕ} (hm : 3 ≤ mHi) (yHi : Fin mHi → Fp5Model) :
    IsMultilinear (fun zHi => eqPiCM hm zHi yHi) := by
  let S01 : Finset (Fin mHi) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hL : IsMultilinear (fun zHi : Fin mHi → Fp5Model =>
      eqBitM (zHi ⟨0, by omega⟩) (yHi ⟨0, by omega⟩) *
      eqBitM (1 - zHi ⟨1, by omega⟩) (yHi ⟨1, by omega⟩)) := by
    intro z j t
    dsimp only
    by_cases h0 : j = ⟨0, by omega⟩
    · subst h0
      have hne : (⟨1, by omega⟩ : Fin mHi) ≠ ⟨0, by omega⟩ := by intro h; cases h
      simp only [Function.update_self, Function.update_of_ne hne, eqBitM]; ring
    · by_cases h1 : j = ⟨1, by omega⟩
      · subst h1
        have hne : (⟨0, by omega⟩ : Fin mHi) ≠ ⟨1, by omega⟩ := by intro h; cases h
        simp only [Function.update_self, Function.update_of_ne hne, eqBitM]; ring
      · simp only [Function.update_of_ne (Ne.symm h0), Function.update_of_ne (Ne.symm h1)]; ring
  refine isMultilinear_disjoint_mul (S := S01) hL
    (isMultilinear_shift_tail (s := 2) (by omega) (eqSuccM_isMultilinear_right _)) ?_ ?_
  · intro x j u hj
    simp only [S01, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [Function.update_of_ne (Ne.symm hj.1), Function.update_of_ne (Ne.symm hj.2)]
  · intro x j u hj
    simp only [S01, Finset.mem_insert, Finset.mem_singleton] at hj
    congr 1; funext i
    have hne : (⟨i.val + 2, by omega⟩ : Fin mHi) ≠ j := by
      rcases hj with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
    exact Function.update_of_ne hne u x

theorem eqPiCM_isMultilinear_right {mHi : ℕ} (hm : 3 ≤ mHi) (zHi : Fin mHi → Fp5Model) :
    IsMultilinear (fun yHi => eqPiCM hm zHi yHi) := by
  let S01 : Finset (Fin mHi) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hL : IsMultilinear (fun yHi : Fin mHi → Fp5Model =>
      eqBitM (zHi ⟨0, by omega⟩) (yHi ⟨0, by omega⟩) *
      eqBitM (1 - zHi ⟨1, by omega⟩) (yHi ⟨1, by omega⟩)) := by
    intro y j t
    dsimp only
    by_cases h0 : j = ⟨0, by omega⟩
    · subst h0
      have hne : (⟨1, by omega⟩ : Fin mHi) ≠ ⟨0, by omega⟩ := by intro h; cases h
      simp only [Function.update_self, Function.update_of_ne hne, eqBitM]; ring
    · by_cases h1 : j = ⟨1, by omega⟩
      · subst h1
        have hne : (⟨0, by omega⟩ : Fin mHi) ≠ ⟨1, by omega⟩ := by intro h; cases h
        simp only [Function.update_self, Function.update_of_ne hne, eqBitM]; ring
      · simp only [Function.update_of_ne (Ne.symm h0), Function.update_of_ne (Ne.symm h1)]; ring
  refine isMultilinear_disjoint_mul (S := S01) hL
    (isMultilinear_shift_tail (s := 2) (by omega) (eqSuccM_isMultilinear_left _)) ?_ ?_
  · intro x j u hj
    simp only [S01, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [Function.update_of_ne (Ne.symm hj.1), Function.update_of_ne (Ne.symm hj.2)]
  · intro x j u hj
    simp only [S01, Finset.mem_insert, Finset.mem_singleton] at hj
    congr 1; funext i
    have hne : (⟨i.val + 2, by omega⟩ : Fin mHi) ≠ j := by
      rcases hj with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
    exact Function.update_of_ne hne u x

private theorem eqPoly_isMultilinear_left {k : ℕ} (y : Fin k → Fp5Model) :
    IsMultilinear (fun x : Fin k → Fp5Model => eqPoly x y) := by
  intro x j t
  dsimp only
  unfold eqPoly
  have hprod : ∀ u : Fp5Model,
      (∏ i : Fin k, ((1 - Function.update x j u i) * (1 - y i) + Function.update x j u i * y i)) =
      ((1 - u) * (1 - y j) + u * y j) *
        ∏ i ∈ Finset.univ.erase j, ((1 - x i) * (1 - y i) + x i * y i) := fun u => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hprod t, hprod 0, hprod 1]; ring

private theorem eqPoly_isMultilinear_right {k : ℕ} (x : Fin k → Fp5Model) :
    IsMultilinear (fun y : Fin k → Fp5Model => eqPoly x y) := by
  have hcomm : (fun y : Fin k → Fp5Model => eqPoly x y) = (fun y => eqPoly y x) := by
    funext y; exact eqPoly_comm x y
  rw [hcomm]; exact eqPoly_isMultilinear_left x

private theorem isMultilinear_add {n : ℕ} {F G : (Fin n → Fp5Model) → Fp5Model}
    (hF : IsMultilinear F) (hG : IsMultilinear G) :
    IsMultilinear (fun x => F x + G x) := fun x j t => by
  dsimp only
  rw [hF x j t, hG x j t]; ring

private theorem isMultilinear_rot_term {mHi : ℕ} (hm : 3 ≤ mHi)
    (rotFn : Fp5Model → Fp5Model → Fp5Model)
    (hRotLin : ∀ a b, rotFn a b = (1 - a) * rotFn 0 b + a * rotFn 1 b ∧
                      rotFn a b = (1 - b) * rotFn a 0 + b * rotFn a 1)
    (h2Fn : Fp5Model → Fp5Model)
    (h2Lin : ∀ c, h2Fn c = (1 - c) * h2Fn 0 + c * h2Fn 1)
    (tailFn : (Fin (mHi - 3) → Fp5Model) → Fp5Model)
    (hTail : IsMultilinear tailFn) :
    IsMultilinear (fun x : Fin mHi → Fp5Model =>
      (h2Fn (x ⟨2, by omega⟩) * tailFn (fun i => x ⟨i.val + 3, by omega⟩)) *
      rotFn (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)) := by
  intro x j t
  dsimp only
  by_cases h0 : j = ⟨0, by omega⟩
  · subst h0
    have hne1 : (⟨1, by omega⟩ : Fin mHi) ≠ ⟨0, by omega⟩ := by intro h; cases h
    have hne2 : (⟨2, by omega⟩ : Fin mHi) ≠ ⟨0, by omega⟩ := by intro h; cases h
    have htail : ∀ u, (fun i : Fin (mHi - 3) => Function.update x ⟨0, by omega⟩ u ⟨i.val + 3, by omega⟩) =
        (fun i => x ⟨i.val + 3, by omega⟩) := fun u => funext fun i =>
      Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega) u x
    simp only [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2, htail]
    rw [(hRotLin t (x ⟨1, by omega⟩)).1]; ring
  · by_cases h1 : j = ⟨1, by omega⟩
    · subst h1
      have hne0 : (⟨0, by omega⟩ : Fin mHi) ≠ ⟨1, by omega⟩ := by intro h; cases h
      have hne2 : (⟨2, by omega⟩ : Fin mHi) ≠ ⟨1, by omega⟩ := by intro h; cases h
      have htail : ∀ u, (fun i : Fin (mHi - 3) => Function.update x ⟨1, by omega⟩ u ⟨i.val + 3, by omega⟩) =
          (fun i => x ⟨i.val + 3, by omega⟩) := fun u => funext fun i =>
        Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega) u x
      simp only [Function.update_self, Function.update_of_ne hne0, Function.update_of_ne hne2, htail]
      rw [(hRotLin (x ⟨0, by omega⟩) t).2]; ring
    · by_cases h2 : j = ⟨2, by omega⟩
      · subst h2
        have hne0 : (⟨0, by omega⟩ : Fin mHi) ≠ ⟨2, by omega⟩ := by intro h; cases h
        have hne1 : (⟨1, by omega⟩ : Fin mHi) ≠ ⟨2, by omega⟩ := by intro h; cases h
        have htail : ∀ u, (fun i : Fin (mHi - 3) => Function.update x ⟨2, by omega⟩ u ⟨i.val + 3, by omega⟩) =
            (fun i => x ⟨i.val + 3, by omega⟩) := fun u => funext fun i =>
          Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega) u x
        simp only [Function.update_self, Function.update_of_ne hne0, Function.update_of_ne hne1, htail]
        rw [h2Lin t]; ring
      · have hne0 : (⟨0, by omega⟩ : Fin mHi) ≠ j := Ne.symm h0
        have hne1 : (⟨1, by omega⟩ : Fin mHi) ≠ j := Ne.symm h1
        have hne2 : (⟨2, by omega⟩ : Fin mHi) ≠ j := Ne.symm h2
        have htail := isMultilinear_shift_tail (s := 3) (by omega) hTail x j t
        dsimp only at htail
        simp only [Function.update_of_ne hne0, Function.update_of_ne hne1, Function.update_of_ne hne2]
        rw [htail]; ring

private theorem eqLaneM_0 (x0 x1 : Fp5Model) : eqLaneM 0 x0 x1 = (1 - x0) * (1 - x1) := by
  unfold eqLaneM; rfl
private theorem eqLaneM_1 (x0 x1 : Fp5Model) : eqLaneM 1 x0 x1 = x0 * (1 - x1) := by
  unfold eqLaneM; rfl
private theorem eqLaneM_2 (x0 x1 : Fp5Model) : eqLaneM 2 x0 x1 = (1 - x0) * x1 := by
  unfold eqLaneM; rfl
private theorem eqLaneM_3 (x0 x1 : Fp5Model) : eqLaneM 3 x0 x1 = x0 * x1 := by
  unfold eqLaneM; rfl

private theorem rotP1M_lin_left (a b y0 y1 : Fp5Model) :
    rotP1M a b y0 y1 = (1 - a) * rotP1M 0 b y0 y1 + a * rotP1M 1 b y0 y1 ∧
    rotP1M a b y0 y1 = (1 - b) * rotP1M a 0 y0 y1 + b * rotP1M a 1 y0 y1 := by
  unfold rotP1M
  simp only [eqLaneM_0, eqLaneM_1, eqLaneM_2, eqLaneM_3]
  constructor <;> ring

private theorem rotP1M_lin_right (z0 z1 a b : Fp5Model) :
    rotP1M z0 z1 a b = (1 - a) * rotP1M z0 z1 0 b + a * rotP1M z0 z1 1 b ∧
    rotP1M z0 z1 a b = (1 - b) * rotP1M z0 z1 a 0 + b * rotP1M z0 z1 a 1 := by
  unfold rotP1M
  simp only [eqLaneM_0, eqLaneM_1, eqLaneM_2, eqLaneM_3]
  constructor <;> ring

private theorem rotM1M_lin_left (a b y0 y1 : Fp5Model) :
    rotM1M a b y0 y1 = (1 - a) * rotM1M 0 b y0 y1 + a * rotM1M 1 b y0 y1 ∧
    rotM1M a b y0 y1 = (1 - b) * rotM1M a 0 y0 y1 + b * rotM1M a 1 y0 y1 := by
  unfold rotM1M
  simp only [eqLaneM_0, eqLaneM_1, eqLaneM_2, eqLaneM_3]
  constructor <;> ring

private theorem rotM1M_lin_right (z0 z1 a b : Fp5Model) :
    rotM1M z0 z1 a b = (1 - a) * rotM1M z0 z1 0 b + a * rotM1M z0 z1 1 b ∧
    rotM1M z0 z1 a b = (1 - b) * rotM1M z0 z1 a 0 + b * rotM1M z0 z1 a 1 := by
  unfold rotM1M
  simp only [eqLaneM_0, eqLaneM_1, eqLaneM_2, eqLaneM_3]
  constructor <;> ring

theorem eqPiBM_isMultilinear_left {mHi : ℕ} (hm : 3 ≤ mHi) (yHi : Fin mHi → Fp5Model) :
    IsMultilinear (fun zHi => eqPiBM hm zHi yHi) := by
  let yRest : Fin (mHi - 3) → Fp5Model := fun i => yHi ⟨i.val + 3, by omega⟩
  have h1 := isMultilinear_rot_term hm
    (fun a b => rotP1M a b (yHi ⟨0, by omega⟩) (yHi ⟨1, by omega⟩))
    (fun a b => rotP1M_lin_left a b _ _)
    (fun c => (1 - c) * yHi ⟨2, by omega⟩) (fun c => by ring)
    (fun zr => eqSuccM yRest zr)
    (eqSuccM_isMultilinear_right yRest)
  have h2 := isMultilinear_rot_term hm
    (fun a b => rotM1M a b (yHi ⟨0, by omega⟩) (yHi ⟨1, by omega⟩))
    (fun a b => rotM1M_lin_left a b _ _)
    (fun c => c * (1 - yHi ⟨2, by omega⟩)) (fun c => by ring)
    (fun zr => eqPoly zr yRest)
    (eqPoly_isMultilinear_left yRest)
  exact isMultilinear_add h1 h2

theorem eqPiBM_isMultilinear_right {mHi : ℕ} (hm : 3 ≤ mHi) (zHi : Fin mHi → Fp5Model) :
    IsMultilinear (fun yHi => eqPiBM hm zHi yHi) := by
  let zRest : Fin (mHi - 3) → Fp5Model := fun i => zHi ⟨i.val + 3, by omega⟩
  have h1 := isMultilinear_rot_term hm
    (fun a b => rotP1M (zHi ⟨0, by omega⟩) (zHi ⟨1, by omega⟩) a b)
    (fun a b => rotP1M_lin_right _ _ a b)
    (fun c => (1 - zHi ⟨2, by omega⟩) * c) (fun c => by ring)
    (fun yr => eqSuccM yr zRest)
    (eqSuccM_isMultilinear_left zRest)
  have h2 := isMultilinear_rot_term hm
    (fun a b => rotM1M (zHi ⟨0, by omega⟩) (zHi ⟨1, by omega⟩) a b)
    (fun a b => rotM1M_lin_right _ _ a b)
    (fun c => zHi ⟨2, by omega⟩ * (1 - c)) (fun c => by ring)
    (fun yr => eqPoly zRest yr)
    (eqPoly_isMultilinear_right zRest)
  exact isMultilinear_add h1 h2

theorem eqPiDM_isMultilinear_left {mHi : ℕ} (hm : 3 ≤ mHi) (yHi : Fin mHi → Fp5Model) :
    IsMultilinear (fun zHi => eqPiDM hm zHi yHi) := by
  let yRest : Fin (mHi - 3) → Fp5Model := fun i => yHi ⟨i.val + 3, by omega⟩
  have h1 := isMultilinear_rot_term hm
    (fun a b => rotM1M a b (yHi ⟨0, by omega⟩) (yHi ⟨1, by omega⟩))
    (fun a b => rotM1M_lin_left a b _ _)
    (fun c => (1 - c) * yHi ⟨2, by omega⟩) (fun c => by ring)
    (fun zr => eqSuccM yRest zr)
    (eqSuccM_isMultilinear_right yRest)
  have h2 := isMultilinear_rot_term hm
    (fun a b => rotP1M a b (yHi ⟨0, by omega⟩) (yHi ⟨1, by omega⟩))
    (fun a b => rotP1M_lin_left a b _ _)
    (fun c => c * (1 - yHi ⟨2, by omega⟩)) (fun c => by ring)
    (fun zr => eqPoly zr yRest)
    (eqPoly_isMultilinear_left yRest)
  exact isMultilinear_add h1 h2

theorem eqPiDM_isMultilinear_right {mHi : ℕ} (hm : 3 ≤ mHi) (zHi : Fin mHi → Fp5Model) :
    IsMultilinear (fun yHi => eqPiDM hm zHi yHi) := by
  let zRest : Fin (mHi - 3) → Fp5Model := fun i => zHi ⟨i.val + 3, by omega⟩
  have h1 := isMultilinear_rot_term hm
    (fun a b => rotM1M (zHi ⟨0, by omega⟩) (zHi ⟨1, by omega⟩) a b)
    (fun a b => rotM1M_lin_right _ _ a b)
    (fun c => (1 - zHi ⟨2, by omega⟩) * c) (fun c => by ring)
    (fun yr => eqSuccM yr zRest)
    (eqSuccM_isMultilinear_left zRest)
  have h2 := isMultilinear_rot_term hm
    (fun a b => rotP1M (zHi ⟨0, by omega⟩) (zHi ⟨1, by omega⟩) a b)
    (fun a b => rotP1M_lin_right _ _ a b)
    (fun c => zHi ⟨2, by omega⟩ * (1 - c)) (fun c => by ring)
    (fun yr => eqPoly zRest yr)
    (eqPoly_isMultilinear_right zRest)
  exact isMultilinear_add h1 h2

private theorem natOfBits_split2 {mHi : ℕ} (hm : 3 ≤ mHi) (b : Fin mHi → Bool) :
    natOfBits b = (b ⟨0, by omega⟩).toNat + 2 * (b ⟨1, by omega⟩).toNat +
      4 * natOfBits (fun i : Fin (mHi - 2) => b ⟨i.val + 2, by omega⟩) := by
  rw [natOfBits_eq_sum, natOfBits_eq_sum]
  have hsum : (∑ i : Fin mHi, if b i then 2 ^ i.val else 0) =
      (if b ⟨0, by omega⟩ then 1 else 0) +
      (if b ⟨1, by omega⟩ then 2 else 0) +
      ∑ i : Fin (mHi - 2), if b ⟨i.val + 2, by omega⟩ then 2 ^ (i.val + 2) else 0 := by
    let e : (Fin 2 ⊕ Fin (mHi - 2)) ≃ Fin mHi :=
      (finSumFinEquiv (m := 2) (n := mHi - 2)).trans (finCongr (by omega))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fin.sum_univ_two]
    have h0 : e (Sum.inl 0) = ⟨0, by omega⟩ := Fin.ext rfl
    have h1 : e (Sum.inl 1) = ⟨1, by omega⟩ := Fin.ext rfl
    have hr : ∀ i : Fin (mHi - 2), e (Sum.inr i) = ⟨i.val + 2, by omega⟩ := fun i =>
      Fin.ext (by simp [e, Nat.add_comm])
    simp only [h0, h1, hr, pow_zero, pow_one]
  rw [hsum, Finset.mul_sum]
  have h0 : (if b ⟨0, by omega⟩ then 1 else 0) = (b ⟨0, by omega⟩).toNat := by cases b ⟨0, by omega⟩ <;> rfl
  have h1 : (if b ⟨1, by omega⟩ then 2 else 0) = 2 * (b ⟨1, by omega⟩).toNat := by cases b ⟨1, by omega⟩ <;> rfl
  rw [h0, h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hbi : b ⟨i.val + 2, by omega⟩ = true <;> simp [hbi, pow_add, mul_comm]

private theorem natOfBits_split3 {mHi : ℕ} (hm : 3 ≤ mHi) (b : Fin mHi → Bool) :
    natOfBits (fun i : Fin (mHi - 2) => b ⟨i.val + 2, by omega⟩) =
      (b ⟨2, by omega⟩).toNat + 2 * natOfBits (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) := by
  have hm2 : mHi - 2 = (mHi - 3) + 1 := by omega
  let b2 : Fin (mHi - 2) → Bool := fun i => b ⟨i.val + 2, by omega⟩
  let b2' : Fin ((mHi - 3) + 1) → Bool := fun i => b2 ⟨i.val, by omega⟩
  have h1 : natOfBits b2 = natOfBits b2' := by
    rw [natOfBits_eq_sum, natOfBits_eq_sum]
    rw [← Equiv.sum_comp (finCongr hm2.symm)]
    rfl
  rw [h1]
  have hcons : b2' = Fin.cons (b ⟨2, by omega⟩) (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [b2', b2, Nat.add_assoc]
  rw [hcons, natOfBits_cons]
  cases b ⟨2, by omega⟩ <;> simp

private theorem eqPoly_bool_ind {k : ℕ} (x y : Fin k → Bool) :
    eqPoly (fun i => bitF (F := Fp5Model) (x i)) (fun i => bitF (F := Fp5Model) (y i)) =
      if x = y then 1 else 0 := by
  unfold eqPoly
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte]
    exact Finset.prod_eq_one fun i _ => by cases x i <;> simp [bitF]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by cases hx : x i <;> cases hy : y i <;> simp_all [bitF])

private theorem eqPi_bool_indicator {mHi : ℕ} (hm : 3 ≤ mHi) (z b : Fin mHi → Bool) :
    let h := natOfBits z / 4
    let L := natOfBits z % 4
    eqPiAM hm (fun i => bitF (z i)) (fun i => bitF (b i)) =
      (if h ≠ 0 ∧ natOfBits b = macroIdx (piA h L).1 (piA h L).2 then 1 else 0) ∧
    eqPiBM hm (fun i => bitF (z i)) (fun i => bitF (b i)) =
      (if h ≠ 0 ∧ natOfBits b = macroIdx (piB h L).1 (piB h L).2 then 1 else 0) ∧
    eqPiCM hm (fun i => bitF (z i)) (fun i => bitF (b i)) =
      (if h ≠ 0 ∧ natOfBits b = macroIdx (piC h L).1 (piC h L).2 then 1 else 0) ∧
    eqPiDM hm (fun i => bitF (z i)) (fun i => bitF (b i)) =
      (if h ≠ 0 ∧ natOfBits b = macroIdx (piD h L).1 (piD h L).2 then 1 else 0) := by
  intro h L
  have hz2 := natOfBits_split2 hm z
  have hb2 := natOfBits_split2 hm b
  have hz3 := natOfBits_split3 hm z
  have hb3 := natOfBits_split3 hm b
  set zL := (z ⟨0, by omega⟩).toNat + 2 * (z ⟨1, by omega⟩).toNat
  set bL := (b ⟨0, by omega⟩).toNat + 2 * (b ⟨1, by omega⟩).toNat
  set zH := natOfBits (fun i : Fin (mHi - 2) => z ⟨i.val + 2, by omega⟩)
  set bH := natOfBits (fun i : Fin (mHi - 2) => b ⟨i.val + 2, by omega⟩)
  have hzLlt : zL < 4 := by
    change (z ⟨0, by omega⟩).toNat + 2 * (z ⟨1, by omega⟩).toNat < 4
    cases z ⟨0, by omega⟩ <;> cases z ⟨1, by omega⟩ <;> simp
  have hbLlt : bL < 4 := by
    change (b ⟨0, by omega⟩).toNat + 2 * (b ⟨1, by omega⟩).toNat < 4
    cases b ⟨0, by omega⟩ <;> cases b ⟨1, by omega⟩ <;> simp
  have hhEq : h = zH := by change natOfBits z / 4 = zH; omega
  have hLEq : L = zL := by change natOfBits z % 4 = zL; omega
  have hxor2 : ∀ (u v : Bool), ((u.toNat + 2 * v.toNat) ^^^ 2) = u.toNat + 2 * (!v).toNat := by
    intro u v; cases u <;> cases v <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `eqPiAM`
    unfold eqPiAM
    rw [eqBitM_bool, eqBitM_bool, eqSuccM_bool]
    have hiff : (z ⟨0, by omega⟩ = b ⟨0, by omega⟩ ∧ z ⟨1, by omega⟩ = b ⟨1, by omega⟩ ∧ zH = bH + 1) ↔
        (h ≠ 0 ∧ natOfBits b = macroIdx (piA h L).1 (piA h L).2) := by
      simp only [macroIdx, piA, hhEq, hLEq]
      constructor
      · rintro ⟨h0, h1, hH⟩
        have hbLzL : bL = zL := by simp [bL, zL, h0, h1]
        omega
      · rintro ⟨hne, heq⟩
        have hbH : bH = zH - 1 := by omega
        have hbLzL : bL = zL := by omega
        have h01 : z ⟨0, by omega⟩ = b ⟨0, by omega⟩ ∧ z ⟨1, by omega⟩ = b ⟨1, by omega⟩ := by
          cases hz0 : z ⟨0, by omega⟩ <;> cases hz1 : z ⟨1, by omega⟩ <;>
          cases hb0 : b ⟨0, by omega⟩ <;> cases hb1 : b ⟨1, by omega⟩ <;>
          simp [zL, bL, hz0, hz1, hb0, hb1] at hbLzL ⊢
        exact ⟨h01.1, h01.2, by omega⟩
    change (if z ⟨0, by omega⟩ = b ⟨0, by omega⟩ then (1 : Fp5Model) else 0) *
        (if z ⟨1, by omega⟩ = b ⟨1, by omega⟩ then 1 else 0) *
        (if zH = bH + 1 then 1 else 0) = _
    by_cases h0 : z ⟨0, by omega⟩ = b ⟨0, by omega⟩ <;>
    by_cases h1 : z ⟨1, by omega⟩ = b ⟨1, by omega⟩ <;>
    by_cases h2 : zH = bH + 1 <;>
    simp [h0, h1, h2, ← hiff]
  · -- `eqPiBM`
    unfold eqPiBM
    dsimp only
    rw [eqSuccM_bool, eqPoly_bool_ind, rotP1M_bool, rotM1M_bool]
    have hnatEq : (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
        (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) ↔
        natOfBits (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
        natOfBits (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) :=
      ⟨fun h => congrArg natOfBits h, fun h => natOfBits_injective h⟩
    simp only [macroIdx, piB, hhEq, hLEq, hnatEq]
    cases hz2b : z ⟨2, by omega⟩ <;> cases hb2b : b ⟨2, by omega⟩ <;>
      simp only [hz2b, hb2b, Bool.toNat_false, Bool.toNat_true, bitF_false, bitF_true,
        sub_zero, sub_self, zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at hz3 hb3 ⊢
    · have hne : ¬ (zH ≠ 0 ∧ natOfBits b = 4 * (zH - 1) + (if zH % 2 == 0 then (zL + 1) % 4 else (zL + 3) % 4)) := by
        intro ⟨h0, heq⟩
        have hmod : (if zH % 2 == 0 then (zL + 1) % 4 else (zL + 3) % 4) < 4 := by
          split_ifs <;> exact Nat.mod_lt _ (by decide)
        omega
      simp only [hne, ↓reduceIte]
    · have hev : (zH % 2 == 0) = true := by simp; omega
      simp only [hev, ↓reduceIte]
      have hiff : (natOfBits (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
            natOfBits (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) + 1 ∧
            bL = (zL + 1) % 4) ↔ (zH ≠ 0 ∧ natOfBits b = 4 * (zH - 1) + (zL + 1) % 4) := by
        omega
      by_cases hc1 : natOfBits (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
          natOfBits (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) + 1 <;>
      by_cases hc2 : bL = (zL + 1) % 4 <;>
      simp [hc1, hc2, ← hiff, zL, bL]
    · have hodd : (zH % 2 == 0) = false := by simp; omega
      simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      have hiff : (natOfBits (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
            natOfBits (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) ∧
            bL = (zL + 3) % 4) ↔ (zH ≠ 0 ∧ natOfBits b = 4 * (zH - 1) + (zL + 3) % 4) := by
        omega
      by_cases hc1 : natOfBits (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
          natOfBits (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) <;>
      by_cases hc2 : bL = (zL + 3) % 4 <;>
      simp [hc1, hc2, ← hiff, zL, bL]
    · have hne : ¬ (zH ≠ 0 ∧ natOfBits b = 4 * (zH - 1) + (if zH % 2 == 0 then (zL + 1) % 4 else (zL + 3) % 4)) := by
        intro ⟨h0, heq⟩
        have hmod : (if zH % 2 == 0 then (zL + 1) % 4 else (zL + 3) % 4) < 4 := by
          split_ifs <;> exact Nat.mod_lt _ (by decide)
        omega
      simp only [hne, ↓reduceIte]
  · -- `eqPiCM`
    unfold eqPiCM
    have h1sub : (1 : Fp5Model) - bitF (z ⟨1, by omega⟩) = bitF (!(z ⟨1, by omega⟩)) := by
      cases z ⟨1, by omega⟩ <;> simp [bitF]
    rw [h1sub, eqBitM_bool, eqBitM_bool, eqSuccM_bool]
    have hiff : (z ⟨0, by omega⟩ = b ⟨0, by omega⟩ ∧ (!(z ⟨1, by omega⟩)) = b ⟨1, by omega⟩ ∧ zH = bH + 1) ↔
        (h ≠ 0 ∧ natOfBits b = macroIdx (piC h L).1 (piC h L).2) := by
      simp only [macroIdx, piC, hhEq, hLEq, zL, hxor2]
      constructor
      · rintro ⟨h0, h1, hH⟩
        have hbLzL : bL = (z ⟨0, by omega⟩).toNat + 2 * (!(z ⟨1, by omega⟩)).toNat := by
          simp [bL, h0, h1]
        omega
      · rintro ⟨hne, heq⟩
        have hxorLt : (z ⟨0, by omega⟩).toNat + 2 * (!(z ⟨1, by omega⟩)).toNat < 4 := by
          cases z ⟨0, by omega⟩ <;> cases z ⟨1, by omega⟩ <;> simp
        have hbH : bH = zH - 1 := by omega
        have hbLzL : bL = (z ⟨0, by omega⟩).toNat + 2 * (!(z ⟨1, by omega⟩)).toNat := by omega
        have h01 : z ⟨0, by omega⟩ = b ⟨0, by omega⟩ ∧ (!(z ⟨1, by omega⟩)) = b ⟨1, by omega⟩ := by
          cases hz0 : z ⟨0, by omega⟩ <;> cases hz1 : z ⟨1, by omega⟩ <;>
          cases hb0 : b ⟨0, by omega⟩ <;> cases hb1 : b ⟨1, by omega⟩ <;>
          simp [bL, hz0, hz1, hb0, hb1] at hbLzL ⊢
        exact ⟨h01.1, h01.2, by omega⟩
    change (if z ⟨0, by omega⟩ = b ⟨0, by omega⟩ then (1 : Fp5Model) else 0) *
        (if (!(z ⟨1, by omega⟩)) = b ⟨1, by omega⟩ then 1 else 0) *
        (if zH = bH + 1 then 1 else 0) = _
    by_cases h0 : z ⟨0, by omega⟩ = b ⟨0, by omega⟩ <;>
    by_cases h1 : (!(z ⟨1, by omega⟩)) = b ⟨1, by omega⟩ <;>
    by_cases h2 : zH = bH + 1 <;>
    simp [h0, h1, h2, ← hiff]
  · -- `eqPiDM`
    unfold eqPiDM
    dsimp only
    rw [eqSuccM_bool, eqPoly_bool_ind, rotP1M_bool, rotM1M_bool]
    have hnatEq : (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
        (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) ↔
        natOfBits (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
        natOfBits (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) :=
      ⟨fun h => congrArg natOfBits h, fun h => natOfBits_injective h⟩
    simp only [macroIdx, piD, hhEq, hLEq, hnatEq]
    cases hz2b : z ⟨2, by omega⟩ <;> cases hb2b : b ⟨2, by omega⟩ <;>
      simp only [hz2b, hb2b, Bool.toNat_false, Bool.toNat_true, bitF_false, bitF_true,
        sub_zero, sub_self, zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at hz3 hb3 ⊢
    · have hne : ¬ (zH ≠ 0 ∧ natOfBits b = 4 * (zH - 1) + (if zH % 2 == 0 then (zL + 3) % 4 else (zL + 1) % 4)) := by
        intro ⟨h0, heq⟩
        have hmod : (if zH % 2 == 0 then (zL + 3) % 4 else (zL + 1) % 4) < 4 := by
          split_ifs <;> exact Nat.mod_lt _ (by decide)
        omega
      simp only [hne, ↓reduceIte]
    · have hev : (zH % 2 == 0) = true := by simp; omega
      simp only [hev, ↓reduceIte]
      have hiff : (natOfBits (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
            natOfBits (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) + 1 ∧
            bL = (zL + 3) % 4) ↔ (zH ≠ 0 ∧ natOfBits b = 4 * (zH - 1) + (zL + 3) % 4) := by
        omega
      by_cases hc1 : natOfBits (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
          natOfBits (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) + 1 <;>
      by_cases hc2 : bL = (zL + 3) % 4 <;>
      simp [hc1, hc2, ← hiff, zL, bL]
    · have hodd : (zH % 2 == 0) = false := by simp; omega
      simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      have hiff : (natOfBits (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
            natOfBits (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) ∧
            bL = (zL + 1) % 4) ↔ (zH ≠ 0 ∧ natOfBits b = 4 * (zH - 1) + (zL + 1) % 4) := by
        omega
      by_cases hc1 : natOfBits (fun i : Fin (mHi - 3) => z ⟨i.val + 3, by omega⟩) =
          natOfBits (fun i : Fin (mHi - 3) => b ⟨i.val + 3, by omega⟩) <;>
      by_cases hc2 : bL = (zL + 1) % 4 <;>
      simp [hc1, hc2, ← hiff, zL, bL]
    · have hne : ¬ (zH ≠ 0 ∧ natOfBits b = 4 * (zH - 1) + (if zH % 2 == 0 then (zL + 3) % 4 else (zL + 1) % 4)) := by
        intro ⟨h0, heq⟩
        have hmod : (if zH % 2 == 0 then (zL + 3) % 4 else (zL + 1) % 4) < 4 := by
          split_ifs <;> exact Nat.mod_lt _ (by decide)
        omega
      simp only [hne, ↓reduceIte]

/-! ## 3. True Multilinear Macro-Row & ShiftIn Evaluations & Shift-Batching Hypercube Sum -/

/-- Lift a base-field macro-row `w : MacroRow Goldilocks` into `MacroRow Fp5Model`. -/
def macroRowBaseToModel (w : MacroRow Goldilocks) : MacroRow Fp5Model :=
  fun b c => Fp5Model.embedHom (Goldilocks.toZMod (w b c))

/-- Convert `MacroRow GoldilocksExt5` to `MacroRow Fp5Model`. -/
def macroRowToModel (w : MacroRow GoldilocksExt5) : MacroRow Fp5Model :=
  fun b c => GoldilocksExt5.toModel (w b c)

/-- Convert `ShiftIn GoldilocksExt5` to `ShiftIn Fp5Model`. -/
def shiftInToModel (s : ShiftIn GoldilocksExt5) : ShiftIn Fp5Model where
  aIn j := GoldilocksExt5.toModel (s.aIn j)
  cIn j := GoldilocksExt5.toModel (s.cIn j)
  bIn j := GoldilocksExt5.toModel (s.bIn j)
  dIn j := GoldilocksExt5.toModel (s.dIn j)
  sGPrev r := GoldilocksExt5.toModel (s.sGPrev r)
  sBInitPrev r := GoldilocksExt5.toModel (s.sBInitPrev r)

/-- Extend a finite trace `W : Fin (2 ^ mHi) → MacroRow Goldilocks` to `Nat → MacroRow Goldilocks`
by padding out-of-range rows with `0`. -/
def traceToNat {mHi : ℕ} (W : Fin (2 ^ mHi) → MacroRow Goldilocks) : Nat → MacroRow Goldilocks :=
  fun idx => if h : idx < 2 ^ mHi then W ⟨idx, h⟩ else fun _ _ => Goldilocks.zero

/-- True multilinear evaluation of the `80`-slot `MacroRow` of `W` at `zHi : Fin mHi → Fp5Model`. -/
def mleMacroRow {mHi : ℕ} (W : Fin (2 ^ mHi) → MacroRow Goldilocks)
    (zHi : Fin mHi → Fp5Model) : MacroRow Fp5Model :=
  fun bank col =>
    Multilinear.mleEval
      (fun b : Fin mHi → Bool =>
        Fp5Model.embedHom (Goldilocks.toZMod (W ⟨natOfBits b, natOfBits_lt b⟩ bank col)))
      zHi

/-- True base-field `ShiftIn` at macro-row `b : Fin mHi → Bool` lifted to `Fp5Model`. -/
def shiftInAtModel {mHi : ℕ} (W : Fin (2 ^ mHi) → MacroRow Goldilocks)
    (b : Fin mHi → Bool) : ShiftIn Fp5Model :=
  let s := shiftInAt (traceToNat W) (natOfBits b / 4) (natOfBits b % 4)
  { aIn := fun j => Fp5Model.embedHom (Goldilocks.toZMod (s.aIn j))
    cIn := fun j => Fp5Model.embedHom (Goldilocks.toZMod (s.cIn j))
    bIn := fun j => Fp5Model.embedHom (Goldilocks.toZMod (s.bIn j))
    dIn := fun j => Fp5Model.embedHom (Goldilocks.toZMod (s.dIn j))
    sGPrev := fun r => Fp5Model.embedHom (Goldilocks.toZMod (s.sGPrev r))
    sBInitPrev := fun r => Fp5Model.embedHom (Goldilocks.toZMod (s.sBInitPrev r)) }

/-- True multilinear evaluation of the `40`-slot `ShiftIn` of `W` at `zHi : Fin mHi → Fp5Model`. -/
def mleShiftIn {mHi : ℕ} (W : Fin (2 ^ mHi) → MacroRow Goldilocks)
    (zHi : Fin mHi → Fp5Model) : ShiftIn Fp5Model where
  aIn j := Multilinear.mleEval (fun b => (shiftInAtModel W b).aIn j) zHi
  cIn j := Multilinear.mleEval (fun b => (shiftInAtModel W b).cIn j) zHi
  bIn j := Multilinear.mleEval (fun b => (shiftInAtModel W b).bIn j) zHi
  dIn j := Multilinear.mleEval (fun b => (shiftInAtModel W b).dIn j) zHi
  sGPrev r := Multilinear.mleEval (fun b => (shiftInAtModel W b).sGPrev r) zHi
  sBInitPrev r := Multilinear.mleEval (fun b => (shiftInAtModel W b).sBInitPrev r) zHi

private theorem sum_eqPi_eq_mleShift {mHi : ℕ} (_hm : 3 ≤ mHi)
    (eqPi : (Fin mHi → Fp5Model) → (Fin mHi → Fp5Model) → Fp5Model)
    (hLin : ∀ y, IsMultilinear (fun z => eqPi z y))
    (piFn : Nat → Nat → Nat × Nat)
    (hBool : ∀ z b : Fin mHi → Bool,
      eqPi (fun i => bitF (z i)) (fun i => bitF (b i)) =
        if natOfBits z / 4 ≠ 0 ∧
           natOfBits b = macroIdx (piFn (natOfBits z / 4) (natOfBits z % 4)).1
                                  (piFn (natOfBits z / 4) (natOfBits z % 4)).2
        then 1 else 0)
    (hLt : ∀ h L, h ≠ 0 → L < 4 → 4 * h + L < 2 ^ mHi →
      macroIdx (piFn h L).1 (piFn h L).2 < 2 ^ mHi)
    (f : Fin (2 ^ mHi) → Fp5Model) (zHi : Fin mHi → Fp5Model) :
    (∑ a : Fin mHi → Bool, eqPi zHi (fun i => bitF (a i)) * f ⟨natOfBits a, natOfBits_lt a⟩) =
      Multilinear.mleEval (fun z : Fin mHi → Bool =>
        if natOfBits z / 4 = 0 then 0
        else
          let idx := macroIdx (piFn (natOfBits z / 4) (natOfBits z % 4)).1
                              (piFn (natOfBits z / 4) (natOfBits z % 4)).2
          if hlt : idx < 2 ^ mHi then f ⟨idx, hlt⟩ else 0) zHi := by
  have hML : IsMultilinear (fun z : Fin mHi → Fp5Model =>
      ∑ a : Fin mHi → Bool, eqPi z (fun i => bitF (a i)) * f ⟨natOfBits a, natOfBits_lt a⟩) := by
    intro z j t
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := hLin (fun i => bitF (a i)) z j t
    dsimp only at h
    rw [h]; ring
  rw [mleEval_eq_of_bool_eq hML]
  intro z
  have hzlt := natOfBits_lt z
  have hdiv : 4 * (natOfBits z / 4) + natOfBits z % 4 = natOfBits z := by omega
  by_cases hh0 : natOfBits z / 4 = 0
  · simp only [hh0, ↓reduceIte]
    exact Finset.sum_eq_zero fun a _ => by rw [hBool z a]; simp [hh0]
  · simp only [hh0, ↓reduceIte]
    set idx := macroIdx (piFn (natOfBits z / 4) (natOfBits z % 4)).1
                        (piFn (natOfBits z / 4) (natOfBits z % 4)).2
    have hidxLt : idx < 2 ^ mHi := hLt _ _ hh0 (Nat.mod_lt _ (by decide)) (by omega)
    simp only [hidxLt, ↓reduceDIte]
    let a0 : Fin mHi → Bool := bitsOfNat mHi idx
    rw [Finset.sum_eq_single a0]
    · rw [hBool z a0]
      have ha0 : natOfBits a0 = idx := natOfBits_bitsOfNat hidxLt
      have hcond : natOfBits z / 4 ≠ 0 ∧
          natOfBits a0 = macroIdx (piFn (natOfBits z / 4) (natOfBits z % 4)).1
                                  (piFn (natOfBits z / 4) (natOfBits z % 4)).2 := ⟨hh0, ha0⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), one_mul]
      congr 1; exact Fin.ext ha0
    · intro a _ hne
      rw [hBool z a]
      have hna : ¬ (natOfBits z / 4 ≠ 0 ∧
          natOfBits a = macroIdx (piFn (natOfBits z / 4) (natOfBits z % 4)).1
                                 (piFn (natOfBits z / 4) (natOfBits z % 4)).2) := fun hc =>
        hne (by rw [← bitsOfNat_natOfBits a, hc.2])
      rw [ite_eq_right_iff.mpr (fun h => absurd h hna), zero_mul]
    · intro h; exact absurd (Finset.mem_univ a0) h

/-- `Fp5Model` bilinear `foldQuad`. -/
def foldQuadM (v0 v1 v2 v3 z0 z1 : Fp5Model) : Fp5Model :=
  (1 - z1) * ((1 - z0) * v0 + z0 * v1) + z1 * ((1 - z0) * v2 + z0 * v3)

theorem foldQuad_refines (v0 v1 v2 v3 b0 b1 : GoldilocksExt5) :
    GoldilocksExt5.toModel (foldQuad v0 v1 v2 v3 b0 b1) =
      foldQuadM (GoldilocksExt5.toModel v0) (GoldilocksExt5.toModel v1)
                (GoldilocksExt5.toModel v2) (GoldilocksExt5.toModel v3)
                (GoldilocksExt5.toModel b0) (GoldilocksExt5.toModel b1) := by
  unfold foldQuad foldQuadM Cryptix.CertiWHIR.foldPair
  simp only [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub, ext5_toModel_one]

/-- `Fp5Model` refinement of `evalShiftBatchWeights` (`m ≥ 5`). -/
def shiftBatchWeightsM {m : ℕ} (hm : 5 ≤ m) (z0 z1 muA muB muC muD : Fp5Model)
    (zHi : Fin (m - 2) → Fp5Model) (x : Fin m → Fp5Model) :
    Fp5Model × Fp5Model × Fp5Model × Fp5Model :=
  let b0 := x ⟨0, by omega⟩
  let b1 := x ⟨1, by omega⟩
  let xHi : Fin (m - 2) → Fp5Model := fun i => x ⟨i.val + 2, by omega⟩
  let eqBankCur := eqBitM z0 b0 * eqBitM z1 b1
  let eqBank2 := (1 - b0) * b1
  let eqBank3 := b0 * b1
  let baseW := eqBankCur * eqPoly zHi xHi
  let pa := eqPiAM (by omega) zHi xHi
  let pb := eqPiBM (by omega) zHi xHi
  let pc := eqPiCM (by omega) zHi xHi
  let pd := eqPiDM (by omega) zHi xHi
  let wA := baseW + muA * (eqBank2 * pa) + muB * (eqBank3 * pb)
  let wB := baseW + muC * (eqBank2 * pc) + muD * (eqBank3 * pd)
  let selShift := (muA * pa + muB * pb) + (muC * pc + muD * pd)
  let wS := baseW + eqBank3 * selShift
  (wA, wB, wS, baseW)

/-- `Fp5Model` refinement of `shiftBatchInitialClaim`. -/
def shiftBatchInitialClaimM (w : MacroRow Fp5Model) (sIn : ShiftIn Fp5Model)
    (z0 z1 muA muB muC muD gammaSh : Fp5Model) : Fp5Model :=
  (∑ c : Fin 20, gammaSh ^ c.val * foldQuadM (w 0 c) (w 1 c) (w 2 c) (w 3 c) z0 z1) +
  (∑ j : Fin 8,
    (gammaSh ^ j.val * (muA * sIn.aIn j + muB * sIn.bIn j) +
     gammaSh ^ (8 + j.val) * (muC * sIn.cIn j + muD * sIn.dIn j))) +
  gammaSh ^ 16 * ((muA * sIn.sGPrev 0 + muB * sIn.sGPrev 1) +
                  (muC * sIn.sGPrev 2 + muD * sIn.sGPrev 3)) +
  gammaSh ^ 17 * ((muA * sIn.sBInitPrev 0 + muB * sIn.sBInitPrev 1) +
                  (muC * sIn.sBInitPrev 2 + muD * sIn.sBInitPrev 3))

/-- `Fp5Model` refinement of `evalShiftBatchTarget`. -/
def shiftBatchTargetM (wA wB wS wC gammaSh : Fp5Model) (targets : Fin 20 → Fp5Model) : Fp5Model :=
  wA * (∑ c : Fin 8, gammaSh ^ c.val * targets ⟨c.val, by omega⟩) +
  wB * (∑ c : Fin 8, gammaSh ^ (8 + c.val) * targets ⟨8 + c.val, by omega⟩) +
  wS * (gammaSh ^ 16 * targets 16 + gammaSh ^ 17 * targets 17) +
  wC * (gammaSh ^ 18 * targets 18 + gammaSh ^ 19 * targets 19)

/-- Exact refinement of `evalShiftBatchWeights` to `shiftBatchWeightsM`. -/
theorem evalShiftBatchWeights_refines {m : ℕ} (hm : 5 ≤ m)
    {z0 z1 muA muB muC muD : GoldilocksExt5} {zHi xWhir : Array GoldilocksExt5}
    {wA wB wS wC : GoldilocksExt5}
    (hz : zHi.size = m - 2) (hx : xWhir.size = m)
    (h : evalShiftBatchWeights z0 z1 muA muB muC muD zHi xWhir = some (wA, wB, wS, wC)) :
    (GoldilocksExt5.toModel wA, GoldilocksExt5.toModel wB,
     GoldilocksExt5.toModel wS, GoldilocksExt5.toModel wC) =
    shiftBatchWeightsM hm (GoldilocksExt5.toModel z0) (GoldilocksExt5.toModel z1)
      (GoldilocksExt5.toModel muA) (GoldilocksExt5.toModel muB)
      (GoldilocksExt5.toModel muC) (GoldilocksExt5.toModel muD)
      (Qrom.arrayToFinExt5 (m - 2) zHi) (Qrom.arrayToFinExt5 m xWhir) := by
  unfold evalShiftBatchWeights at h
  have hcond : (xWhir.size < 2 || zHi.size + 2 != xWhir.size) = false := by simp [hx, hz]; omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨eqCur, heq, hsome⟩
  injection hsome with htup
  rcases Prod.mk.inj htup with ⟨rfl, h1⟩
  rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
  have hxHiSz : (xWhir.extract 2 xWhir.size).size = m - 2 := by simp [Array.size_extract, hx]
  have hxHiEq : Qrom.arrayToFinExt5 (m - 2) (xWhir.extract 2 xWhir.size) =
      fun i : Fin (m - 2) => Qrom.arrayToFinExt5 m xWhir ⟨i.val + 2, by omega⟩ :=
    arrayToFinExt5_extract_sub xWhir 2 m (by omega) hx
  have heqM : GoldilocksExt5.toModel eqCur =
      eqPoly (Qrom.arrayToFinExt5 (m - 2) zHi) (Qrom.arrayToFinExt5 (m - 2) (xWhir.extract 2 xWhir.size)) := by
    obtain ⟨_, href⟩ := eqEval_refines heq
    rw [href]
    unfold eqPoly
    rw [← Equiv.prod_comp (finCongr hz.symm)]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold Qrom.arrayToFinExt5
    simp [getElem!_pos zHi i.val (by omega), getElem!_pos (xWhir.extract 2 xWhir.size) i.val (by omega)]
  unfold shiftBatchWeightsM
  simp only [Prod.mk.injEq, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub,
    ext5_toModel_one, eqBit_refines, heqM,
    eqPiA_refines (by omega) hz hxHiSz, eqPiB_refines (by omega) hz hxHiSz,
    eqPiC_refines (by omega) hz hxHiSz, eqPiD_refines (by omega) hz hxHiSz, hxHiEq]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact refinement of `shiftBatchInitialClaim` to `shiftBatchInitialClaimM`. -/
theorem shiftBatchInitialClaim_refines (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5)
    (z0 z1 muA muB muC muD gammaSh : GoldilocksExt5) :
    GoldilocksExt5.toModel (shiftBatchInitialClaim w sIn z0 z1 muA muB muC muD gammaSh) =
      shiftBatchInitialClaimM (macroRowToModel w) (shiftInToModel sIn)
        (GoldilocksExt5.toModel z0) (GoldilocksExt5.toModel z1)
        (GoldilocksExt5.toModel muA) (GoldilocksExt5.toModel muB)
        (GoldilocksExt5.toModel muC) (GoldilocksExt5.toModel muD)
        (GoldilocksExt5.toModel gammaSh) := by
  have ⟨hgsz, hgp⟩ := powersExt5_refines gammaSh 20
  have hgam : ∀ (i : ℕ) (hi : i < 20),
      GoldilocksExt5.toModel (powersExt5 gammaSh 20)[i]! = (GoldilocksExt5.toModel gammaSh) ^ i := fun i hi => by
    rw [getElem!_pos _ _ (by omega)]
    exact hgp i (by omega)
  unfold shiftBatchInitialClaim
  -- Unfold both `for` loops via `list_forIn_id_yield_eq_foldl`
  let gammas := powersExt5 gammaSh 20
  let step1 : GoldilocksExt5 → Fin 20 → GoldilocksExt5 := fun acc cf =>
    acc.add (gammas[cf.val]!.mul (foldQuad (w 0 cf) (w 1 cf) (w 2 cf) (w 3 cf) z0 z1))
  let step2 : GoldilocksExt5 → Fin 8 → GoldilocksExt5 := fun acc jf =>
    let gA := gammas[jf.val]!
    let gB := gammas[8 + jf.val]!
    let acc1 := acc.add (gA.mul ((muA.mul (sIn.aIn jf)).add (muB.mul (sIn.bIn jf))))
    acc1.add (gB.mul ((muC.mul (sIn.cIn jf)).add (muD.mul (sIn.dIn jf))))
  have hfold1 : ∀ (l : List (Fin 20)) (init : GoldilocksExt5),
      GoldilocksExt5.toModel (l.foldl step1 init) =
        GoldilocksExt5.toModel init +
        (l.map fun cf => (GoldilocksExt5.toModel gammaSh) ^ cf.val *
          foldQuadM (macroRowToModel w 0 cf) (macroRowToModel w 1 cf)
                    (macroRowToModel w 2 cf) (macroRowToModel w 3 cf)
                    (GoldilocksExt5.toModel z0) (GoldilocksExt5.toModel z1)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons cf tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, step1, gammas,
        ext5_toModel_add, ext5_toModel_mul, foldQuad_refines, hgam cf.val cf.isLt]
      dsimp only [macroRowToModel]
      ring
  have hfold2 : ∀ (l : List (Fin 8)) (init : GoldilocksExt5),
      GoldilocksExt5.toModel (l.foldl step2 init) =
        GoldilocksExt5.toModel init +
        (l.map fun jf =>
          (GoldilocksExt5.toModel gammaSh) ^ jf.val *
            (GoldilocksExt5.toModel muA * (shiftInToModel sIn).aIn jf +
             GoldilocksExt5.toModel muB * (shiftInToModel sIn).bIn jf) +
          (GoldilocksExt5.toModel gammaSh) ^ (8 + jf.val) *
            (GoldilocksExt5.toModel muC * (shiftInToModel sIn).cIn jf +
             GoldilocksExt5.toModel muD * (shiftInToModel sIn).dIn jf)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons jf tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, step2, gammas,
        ext5_toModel_add, ext5_toModel_mul, hgam jf.val (by omega), hgam (8 + jf.val) (by omega)]
      dsimp only [shiftInToModel]
      ring
  have hrun :
      (Id.run do
        let gammas := powersExt5 gammaSh 20
        let mut acc := GoldilocksExt5.zero
        for cf in List.finRange 20 do
          let folded := foldQuad (w 0 cf) (w 1 cf) (w 2 cf) (w 3 cf) z0 z1
          acc := acc.add (gammas[cf.val]!.mul folded)
        for jf in List.finRange 8 do
          let gA := gammas[jf.val]!
          let gB := gammas[8 + jf.val]!
          acc := acc.add (gA.mul ((muA.mul (sIn.aIn jf)).add (muB.mul (sIn.bIn jf))))
          acc := acc.add (gB.mul ((muC.mul (sIn.cIn jf)).add (muD.mul (sIn.dIn jf))))
        let sgShift :=
          ((muA.mul (sIn.sGPrev 0)).add (muB.mul (sIn.sGPrev 1))).add
          ((muC.mul (sIn.sGPrev 2)).add (muD.mul (sIn.sGPrev 3)))
        let sbiShift :=
          ((muA.mul (sIn.sBInitPrev 0)).add (muB.mul (sIn.sBInitPrev 1))).add
          ((muC.mul (sIn.sBInitPrev 2)).add (muD.mul (sIn.sBInitPrev 3)))
        acc := acc.add (gammas[16]!.mul sgShift)
        acc := acc.add (gammas[17]!.mul sbiShift)
        return acc) =
      let acc1 := (List.finRange 20).foldl step1 GoldilocksExt5.zero
      let acc2 := (List.finRange 8).foldl step2 acc1
      let sgShift :=
        ((muA.mul (sIn.sGPrev 0)).add (muB.mul (sIn.sGPrev 1))).add
        ((muC.mul (sIn.sGPrev 2)).add (muD.mul (sIn.sGPrev 3)))
      let sbiShift :=
        ((muA.mul (sIn.sBInitPrev 0)).add (muB.mul (sIn.sBInitPrev 1))).add
        ((muC.mul (sIn.sBInitPrev 2)).add (muD.mul (sIn.sBInitPrev 3)))
      (acc2.add (gammas[16]!.mul sgShift)).add (gammas[17]!.mul sbiShift) := by
    have h1 := list_forIn_id_yield_eq_foldl (List.finRange 20) GoldilocksExt5.zero
      (fun cf acc => step1 acc cf)
    have h2 := list_forIn_id_yield_eq_foldl (List.finRange 8) ((List.finRange 20).foldl step1 GoldilocksExt5.zero)
      (fun jf acc => step2 acc jf)
    simp only [Id.run_bind, Id.run_pure]
    change (((forIn (m := Id) (List.finRange 8)
      ((forIn (m := Id) (List.finRange 20) GoldilocksExt5.zero
        (fun cf acc => pure (ForInStep.yield (step1 acc cf)))).run)
      (fun jf acc => pure (ForInStep.yield (step2 acc jf)))).run).add _).add _ = _
    rw [h1, h2]
  rw [hrun]
  dsimp only
  rw [ext5_toModel_add, ext5_toModel_add, hfold2, hfold1, ext5_toModel_zero, zero_add]
  have hsum20 : ∀ f : Fin 20 → Fp5Model, ((List.finRange 20).map f).sum = ∑ i : Fin 20, f i := fun f => by
    rw [← Fin.sum_univ_def]
  have hsum8 : ∀ f : Fin 8 → Fp5Model, ((List.finRange 8).map f).sum = ∑ i : Fin 8, f i := fun f => by
    rw [← Fin.sum_univ_def]
  rw [hsum20, hsum8]
  unfold shiftBatchInitialClaimM shiftInToModel
  dsimp only [gammas]
  simp only [ext5_toModel_add, ext5_toModel_mul, hgam 16 (by decide), hgam 17 (by decide)]

/-- Exact refinement of `evalShiftBatchTarget` to `shiftBatchTargetM`. -/
theorem evalShiftBatchTarget_refines {wA wB wS wC gammaSh v : GoldilocksExt5}
    {targets : Array GoldilocksExt5}
    (h : evalShiftBatchTarget wA wB wS wC gammaSh targets = some v) :
    targets.size = 20 ∧
    GoldilocksExt5.toModel v =
      shiftBatchTargetM (GoldilocksExt5.toModel wA) (GoldilocksExt5.toModel wB)
        (GoldilocksExt5.toModel wS) (GoldilocksExt5.toModel wC)
        (GoldilocksExt5.toModel gammaSh) (Qrom.arrayToFinExt5 20 targets) := by
  unfold evalShiftBatchTarget at h
  by_cases hsz : (targets.size != 20) = true
  · simp [hsz] at h
  have h20 : targets.size = 20 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hsz)
  have hszF : (targets.size != 20) = false := Bool.eq_false_iff.mpr hsz
  simp only [hszF, Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨h20, ?_⟩
  have ⟨hgsz, hgp⟩ := powersExt5_refines gammaSh 20
  have hgam : ∀ (i : ℕ) (hi : i < 20),
      GoldilocksExt5.toModel (powersExt5 gammaSh 20)[i]! = (GoldilocksExt5.toModel gammaSh) ^ i := fun i hi => by
    rw [getElem!_pos _ _ (by omega)]
    exact hgp i (by omega)
  let gammas := powersExt5 gammaSh 20
  let step : GoldilocksExt5 → ℕ → GoldilocksExt5 := fun acc c => acc.add (gammas[c]!.mul targets[c]!)
  have hforInOpt : ∀ (a b : ℕ) (init : GoldilocksExt5),
      forIn (m := Option) [a:b] init (fun c acc => pure (ForInStep.yield (step acc c))) =
      some ((forIn (m := Id) [a:b] init (fun c acc => pure (ForInStep.yield (step acc c)))).run) := by
    intro a b init
    rw [range_forIn_eq_list, range_forIn_eq_list, list_forIn_id_yield_eq_foldl]
    have hgo : ∀ (f : GoldilocksExt5 → ℕ → GoldilocksExt5) (l : List ℕ) (acc : GoldilocksExt5),
        forIn (m := Option) l acc (fun c s => pure (ForInStep.yield (f s c))) =
        some (l.foldl f acc) := by
      intro f l; induction l with
      | nil => intro acc; rfl
      | cons x xs ih =>
        intro acc
        simp only [List.forIn_cons, pure, bind, Option.bind]
        exact ih (f acc x)
    exact hgo step (List.range' a (b - a)) init
  have hforInOpt0 : ∀ (b : ℕ) (init : GoldilocksExt5),
      forIn (m := Option) [:b] init (fun c acc => pure (ForInStep.yield (step acc c))) =
      some ((forIn (m := Id) [0:b] init (fun c acc => pure (ForInStep.yield (step acc c)))).run) :=
    fun b init => hforInOpt 0 b init
  change (do
      let sumA ← forIn (m := Option) [:8] GoldilocksExt5.zero (fun c acc => pure (ForInStep.yield (step acc c)))
      let sumB ← forIn (m := Option) [8:16] GoldilocksExt5.zero (fun c acc => pure (ForInStep.yield (step acc c)))
      let sumS ← forIn (m := Option) [16:18] GoldilocksExt5.zero (fun c acc => pure (ForInStep.yield (step acc c)))
      let sumC ← forIn (m := Option) [18:20] GoldilocksExt5.zero (fun c acc => pure (ForInStep.yield (step acc c)))
      some (((wA.mul sumA).add (wB.mul sumB)).add ((wS.mul sumS).add (wC.mul sumC)))) = some v at h
  rw [hforInOpt0 8, hforInOpt 8 16, hforInOpt 16 18, hforInOpt 18 20] at h
  dsimp only [bind, Option.bind] at h
  rw [← Option.some.inj h]
  have hrange : ∀ (a b : ℕ) (hb : a + b ≤ 20),
      GoldilocksExt5.toModel
        ((forIn (m := Id) [a:a + b] GoldilocksExt5.zero
          (fun c acc => pure (ForInStep.yield (step acc c)))).run) =
      ∑ i : Fin b, (GoldilocksExt5.toModel gammaSh) ^ (a + i.val) *
        Qrom.arrayToFinExt5 20 targets ⟨a + i.val, by omega⟩ := by
    intro a b hb
    rw [range_forIn_eq_list, show a + b - a = b by omega, list_forIn_id_yield_eq_foldl]
    induction b with
    | zero => simp [ext5_toModel_zero]
    | succ b ih =>
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul,
        Fin.sum_univ_castSucc]
      dsimp only [step]
      rw [ext5_toModel_add, ih (by omega), ext5_toModel_mul, hgam (a + b) (by omega)]
      rfl
  -- Evaluate the 4 range loops in `evalShiftBatchTarget`
  have hA := hrange 0 8 (by decide)
  have hB := hrange 8 8 (by decide)
  have hS := hrange 16 2 (by decide)
  have hC := hrange 18 2 (by decide)
  simp only [Nat.zero_add] at hA
  change GoldilocksExt5.toModel
    (((wA.mul ((forIn (m := Id) [0:8] GoldilocksExt5.zero (fun c acc => pure (ForInStep.yield (step acc c)))).run)).add
      (wB.mul ((forIn (m := Id) [8:16] GoldilocksExt5.zero (fun c acc => pure (ForInStep.yield (step acc c)))).run))).add
     ((wS.mul ((forIn (m := Id) [16:18] GoldilocksExt5.zero (fun c acc => pure (ForInStep.yield (step acc c)))).run)).add
      (wC.mul ((forIn (m := Id) [18:20] GoldilocksExt5.zero (fun c acc => pure (ForInStep.yield (step acc c)))).run)))) = _
  simp only [ext5_toModel_add, ext5_toModel_mul]
  rw [hA, hB, hS, hC, Fin.sum_univ_two, Fin.sum_univ_two]
  unfold shiftBatchTargetM
  have h16 : (⟨16 + (0 : Fin 2).val, by omega⟩ : Fin 20) = 16 := rfl
  have h17 : (⟨16 + (1 : Fin 2).val, by omega⟩ : Fin 20) = 17 := rfl
  have h18 : (⟨18 + (0 : Fin 2).val, by omega⟩ : Fin 20) = 18 := rfl
  have h19 : (⟨18 + (1 : Fin 2).val, by omega⟩ : Fin 20) = 19 := rfl
  rw [h16, h17, h18, h19]
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
  ring

/-- **Degree-2 Shift-Batching Integrand (`shiftBatchIntegrand`)** over `x : Fin m → Fp5Model`
for a committed base-field trace `W : Fin (2^(m-2)) → MacroRow Goldilocks`. -/
def shiftBatchIntegrand {m : ℕ} (hm : 5 ≤ m) (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (z0 z1 muA muB muC muD gammaSh : Fp5Model) (zHi : Fin (m - 2) → Fp5Model)
    (x : Fin m → Fp5Model) : Fp5Model :=
  let (wA, wB, wS, wC) := shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi x
  shiftBatchTargetM wA wB wS wC gammaSh
    (fun c : Fin 20 => Multilinear.mleEval (colTableOfTrace (by omega) W c) x)

/-- Each weight `(wA, wB, wS, wC)` of `shiftBatchWeightsM` is multilinear (`HasCoordDeg 1`) in `x`. -/
theorem shiftBatchWeightsM_hasCoordDeg_one {m : ℕ} (hm : 5 ≤ m)
    (z0 z1 muA muB muC muD : Fp5Model) (zHi : Fin (m - 2) → Fp5Model) :
    HasCoordDeg 1 (fun x => (shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi x).1) ∧
    HasCoordDeg 1 (fun x => (shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi x).2.1) ∧
    HasCoordDeg 1 (fun x => (shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi x).2.2.1) ∧
    HasCoordDeg 1 (fun x => (shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi x).2.2.2) := by
  let S01 : Finset (Fin m) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hbank : ∀ (f : Fp5Model → Fp5Model → Fp5Model),
      (∀ a b, f a b = (1 - a) * f 0 b + a * f 1 b ∧ f a b = (1 - b) * f a 0 + b * f a 1) →
      IsMultilinear (fun x : Fin m → Fp5Model => f (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)) := fun f hf x j t => by
    dsimp only
    by_cases h0 : j = ⟨0, by omega⟩
    · subst h0
      have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by intro h; cases h
      simp only [Function.update_self, Function.update_of_ne hne]
      exact (hf t (x ⟨1, by omega⟩)).1
    · by_cases h1 : j = ⟨1, by omega⟩
      · subst h1
        have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; cases h
        simp only [Function.update_self, Function.update_of_ne hne]
        exact (hf (x ⟨0, by omega⟩) t).2
      · simp only [Function.update_of_ne (Ne.symm h0), Function.update_of_ne (Ne.symm h1)]; ring
  have hprodML : ∀ (f : Fp5Model → Fp5Model → Fp5Model)
      (g : (Fin (m - 2) → Fp5Model) → Fp5Model),
      (∀ a b, f a b = (1 - a) * f 0 b + a * f 1 b ∧ f a b = (1 - b) * f a 0 + b * f a 1) →
      IsMultilinear g →
      IsMultilinear (fun x : Fin m → Fp5Model =>
        f (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) * g (fun i => x ⟨i.val + 2, by omega⟩)) := fun f g hf hg => by
    refine isMultilinear_disjoint_mul (S := S01) (hbank f hf)
      (isMultilinear_shift_tail (s := 2) (by omega) hg) ?_ ?_
    · intro x j u hj
      simp only [S01, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [Function.update_of_ne (Ne.symm hj.1), Function.update_of_ne (Ne.symm hj.2)]
    · intro x j u hj
      simp only [S01, Finset.mem_insert, Finset.mem_singleton] at hj
      congr 1; funext i
      have hne : (⟨i.val + 2, by omega⟩ : Fin m) ≠ j := by
        rcases hj with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
      exact Function.update_of_ne hne u x
  have hsmul : ∀ (c : Fp5Model) {F : (Fin m → Fp5Model) → Fp5Model},
      IsMultilinear F → IsMultilinear (fun x => c * F x) := fun c F hF x j t => by
    dsimp only
    rw [hF x j t]; ring
  have hBase : IsMultilinear (fun x : Fin m → Fp5Model =>
      eqBitM z0 (x ⟨0, by omega⟩) * eqBitM z1 (x ⟨1, by omega⟩) *
      eqPoly zHi (fun i : Fin (m - 2) => x ⟨i.val + 2, by omega⟩)) :=
    hprodML (fun a b => eqBitM z0 a * eqBitM z1 b) (eqPoly zHi)
      (fun a b => ⟨by unfold eqBitM; ring, by unfold eqBitM; ring⟩)
      (eqPoly_isMultilinear_right zHi)
  have hB2 : ∀ (g : (Fin (m - 2) → Fp5Model) → Fp5Model), IsMultilinear g →
      IsMultilinear (fun x : Fin m → Fp5Model =>
        (1 - x ⟨0, by omega⟩) * x ⟨1, by omega⟩ * g (fun i => x ⟨i.val + 2, by omega⟩)) := fun g hg =>
    hprodML (fun a b => (1 - a) * b) g (fun a b => ⟨by ring, by ring⟩) hg
  have hB3 : ∀ (g : (Fin (m - 2) → Fp5Model) → Fp5Model), IsMultilinear g →
      IsMultilinear (fun x : Fin m → Fp5Model =>
        x ⟨0, by omega⟩ * x ⟨1, by omega⟩ * g (fun i => x ⟨i.val + 2, by omega⟩)) := fun g hg =>
    hprodML (fun a b => a * b) g (fun a b => ⟨by ring, by ring⟩) hg
  have hA := isMultilinear_add (isMultilinear_add hBase
    (hsmul muA (hB2 _ (eqPiAM_isMultilinear_right (by omega) zHi))))
    (hsmul muB (hB3 _ (eqPiBM_isMultilinear_right (by omega) zHi)))
  have hB := isMultilinear_add (isMultilinear_add hBase
    (hsmul muC (hB2 _ (eqPiCM_isMultilinear_right (by omega) zHi))))
    (hsmul muD (hB3 _ (eqPiDM_isMultilinear_right (by omega) zHi)))
  have hS : IsMultilinear (fun x => (shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi x).2.2.1) := by
    have hS' := isMultilinear_add hBase
      (hB3 (fun y => (muA * eqPiAM (by omega) zHi y + muB * eqPiBM (by omega) zHi y) +
                     (muC * eqPiCM (by omega) zHi y + muD * eqPiDM (by omega) zHi y))
        (isMultilinear_add
          (isMultilinear_add
            (fun y j t => by have h := eqPiAM_isMultilinear_right (by omega) zHi y j t; dsimp only at h ⊢; rw [h]; ring)
            (fun y j t => by have h := eqPiBM_isMultilinear_right (by omega) zHi y j t; dsimp only at h ⊢; rw [h]; ring))
          (isMultilinear_add
            (fun y j t => by have h := eqPiCM_isMultilinear_right (by omega) zHi y j t; dsimp only at h ⊢; rw [h]; ring)
            (fun y j t => by have h := eqPiDM_isMultilinear_right (by omega) zHi y j t; dsimp only at h ⊢; rw [h]; ring))))
    exact hS'
  exact ⟨hasCoordDeg_of_isMultilinear hA, hasCoordDeg_of_isMultilinear hB,
    hasCoordDeg_of_isMultilinear hS, hasCoordDeg_of_isMultilinear hBase⟩

/-- `shiftBatchIntegrand` has individual variable degree `≤ 2` (`HasCoordDeg 2`). -/
theorem shiftBatchIntegrand_hasCoordDeg_two {m : ℕ} (hm : 5 ≤ m)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (z0 z1 muA muB muC muD gammaSh : Fp5Model) (zHi : Fin (m - 2) → Fp5Model) :
    HasCoordDeg 2 (shiftBatchIntegrand hm W z0 z1 muA muB muC muD gammaSh zHi) := by
  have ⟨hwA, hwB, hwS, hwC⟩ := shiftBatchWeightsM_hasCoordDeg_one hm z0 z1 muA muB muC muD zHi
  have hcol : ∀ c : Fin 20, HasCoordDeg 1 (fun x => Multilinear.mleEval (colTableOfTrace (by omega) W c) x) :=
    fun c => hasCoordDeg_of_isMultilinear (mleEval_isMultilinear _)
  have hsc : ∀ (a : Fp5Model) {F : (Fin m → Fp5Model) → Fp5Model},
      HasCoordDeg 1 F → HasCoordDeg 1 (fun x => a * F x) := fun a F hF => by
    simpa using hasCoordDeg_mul (hasCoordDeg_const a) hF
  have hsumA : HasCoordDeg 1 (fun x => ∑ c : Fin 8, gammaSh ^ c.val *
      Multilinear.mleEval (colTableOfTrace (by omega) W ⟨c.val, by omega⟩) x) :=
    hasCoordDeg_sum Finset.univ _ fun c _ => hsc _ (hcol _)
  have hsumB : HasCoordDeg 1 (fun x => ∑ c : Fin 8, gammaSh ^ (8 + c.val) *
      Multilinear.mleEval (colTableOfTrace (by omega) W ⟨8 + c.val, by omega⟩) x) :=
    hasCoordDeg_sum Finset.univ _ fun c _ => hsc _ (hcol _)
  have hsumS : HasCoordDeg 1 (fun x =>
      gammaSh ^ 16 * Multilinear.mleEval (colTableOfTrace (by omega) W 16) x +
      gammaSh ^ 17 * Multilinear.mleEval (colTableOfTrace (by omega) W 17) x) :=
    hasCoordDeg_add (hsc _ (hcol 16)) (hsc _ (hcol 17))
  have hsumC : HasCoordDeg 1 (fun x =>
      gammaSh ^ 18 * Multilinear.mleEval (colTableOfTrace (by omega) W 18) x +
      gammaSh ^ 19 * Multilinear.mleEval (colTableOfTrace (by omega) W 19) x) :=
    hasCoordDeg_add (hsc _ (hcol 18)) (hsc _ (hcol 19))
  unfold shiftBatchIntegrand shiftBatchTargetM
  exact hasCoordDeg_add (hasCoordDeg_add (hasCoordDeg_add
    (hasCoordDeg_mul hwA hsumA) (hasCoordDeg_mul hwB hsumB))
    (hasCoordDeg_mul hwS hsumS)) (hasCoordDeg_mul hwC hsumC)

/-- **Exact Shift-Batching Hypercube Sum Theorem (`shiftBatch_hypercubeSum_eq`):**
Summing `shiftBatchIntegrand` over the Boolean hypercube `{0, 1}^m` produces **EXACTLY**
`shiftBatchInitialClaimM (mleMacroRow W zHi) (mleShiftIn W zHi) z0 z1 muA muB muC muD gammaSh`! -/
theorem shiftBatch_hypercubeSum_eq {m : ℕ} (hm : 5 ≤ m)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (z0 z1 muA muB muC muD gammaSh : Fp5Model) (zHi : Fin (m - 2) → Fp5Model) :
    (∑ x : Fin m → Bool,
      shiftBatchIntegrand hm W z0 z1 muA muB muC muD gammaSh zHi (fun i => bitF (x i))) =
    shiftBatchInitialClaimM (mleMacroRow W zHi) (mleShiftIn W zHi) z0 z1 muA muB muC muD gammaSh := by
  let e : (Bool × Bool × (Fin (m - 2) → Bool)) ≃ (Fin m → Bool) :=
    { toFun := fun p i =>
        if h0 : i.val = 0 then p.1
        else if h1 : i.val = 1 then p.2.1
        else p.2.2 ⟨i.val - 2, by omega⟩
      invFun := fun x => (x ⟨0, by omega⟩, x ⟨1, by omega⟩, fun i => x ⟨i.val + 2, by omega⟩)
      left_inv := fun ⟨b0, b1, a⟩ => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        have hne0 : ¬ (i.val + 2 = 0) := by omega
        have hne1 : ¬ (i.val + 2 = 1) := by omega
        simp only [hne0, hne1, ↓reduceDIte]
        exact congrArg a (Fin.ext (Nat.add_sub_cancel i.val 2))
      right_inv := fun x => funext fun i => by
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]
          exact congrArg x (Fin.ext h0.symm)
        · by_cases h1 : i.val = 1
          · simp only [h1, ↓reduceDIte]
            exact congrArg x (Fin.ext h1.symm)
          · simp only [h0, h1, ↓reduceDIte]
            exact congrArg x (Fin.ext (by dsimp only; omega)) }
  have hcolAt : ∀ (b0 b1 : Bool) (a : Fin (m - 2) → Bool) (c : Fin 20),
      Multilinear.mleEval (colTableOfTrace (by omega) W c) (fun i => bitF (e (b0, b1, a) i)) =
      Fp5Model.embedHom (Goldilocks.toZMod
        (W ⟨natOfBits a, natOfBits_lt a⟩ ⟨b0.toNat + 2 * b1.toNat, by cases b0 <;> cases b1 <;> decide⟩ c)) := by
    intro b0 b1 a c
    rw [mleEval_bool]
    unfold colTableOfTrace
    dsimp only
    have hsplit : natOfBits (e (b0, b1, a)) = b0.toNat + 2 * b1.toNat + 4 * natOfBits a := by
      have h := natOfBits_split2 (by omega : 3 ≤ m) (e (b0, b1, a))
      have h0 : e (b0, b1, a) ⟨0, by omega⟩ = b0 := rfl
      have h1 : e (b0, b1, a) ⟨1, by omega⟩ = b1 := rfl
      have htail : (fun i : Fin (m - 2) => e (b0, b1, a) ⟨i.val + 2, by omega⟩) = a := by
        funext i; simp [e]
      rw [h, h0, h1, htail]
    have hblt : b0.toNat + 2 * b1.toNat < 4 := by cases b0 <;> cases b1 <;> decide
    have hdiv : natOfBits (e (b0, b1, a)) / 4 = natOfBits a := by omega
    have hmod : natOfBits (e (b0, b1, a)) % 4 = b0.toNat + 2 * b1.toNat := by omega
    exact congrArg
      (fun p : Fin (2 ^ (m - 2)) × Fin 4 => Fp5Model.embedHom (Goldilocks.toZMod (W p.1 p.2 c)))
      (show (⟨natOfBits (e (b0, b1, a)) / 4, _⟩, ⟨natOfBits (e (b0, b1, a)) % 4, Nat.mod_lt _ (by decide)⟩) =
            (⟨natOfBits a, natOfBits_lt a⟩, ⟨b0.toNat + 2 * b1.toNat, hblt⟩) from
        Prod.ext (Fin.ext hdiv) (Fin.ext hmod))
  -- Helper: base weight sum for any column `c`
  have hBaseSum : ∀ (c : Fin 20),
      (∑ x : Fin m → Bool,
        (eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
         eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
        Multilinear.mleEval (colTableOfTrace (by omega) W c) (fun i => bitF (x i))) =
      foldQuadM (mleMacroRow W zHi 0 c) (mleMacroRow W zHi 1 c)
                (mleMacroRow W zHi 2 c) (mleMacroRow W zHi 3 c) z0 z1 := fun c => by
    refine (Equiv.sum_comp e _).symm.trans ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (b0 b1 : Bool),
        (∑ a : Fin (m - 2) → Bool,
          (eqBitM z0 (bitF b0) * eqBitM z1 (bitF b1) * eqPoly zHi (fun i => bitF (a i))) *
          Fp5Model.embedHom (Goldilocks.toZMod
            (W ⟨natOfBits a, natOfBits_lt a⟩ ⟨b0.toNat + 2 * b1.toNat, by cases b0 <;> cases b1 <;> decide⟩ c))) =
        eqBitM z0 (bitF b0) * eqBitM z1 (bitF b1) *
          mleMacroRow W zHi ⟨b0.toNat + 2 * b1.toNat, by cases b0 <;> cases b1 <;> decide⟩ c := fun b0 b1 => by
      unfold mleMacroRow Multilinear.mleEval
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [eqPoly_comm]; ring
    have hev : ∀ (b0 b1 : Bool) (a : Fin (m - 2) → Bool),
        (eqBitM z0 (bitF (e (b0, b1, a) ⟨0, by omega⟩)) *
         eqBitM z1 (bitF (e (b0, b1, a) ⟨1, by omega⟩)) *
         eqPoly zHi (fun i => bitF (e (b0, b1, a) ⟨i.val + 2, by omega⟩))) *
        Multilinear.mleEval (colTableOfTrace (by omega) W c) (fun i => bitF (e (b0, b1, a) i)) =
        (eqBitM z0 (bitF b0) * eqBitM z1 (bitF b1) * eqPoly zHi (fun i => bitF (a i))) *
        Fp5Model.embedHom (Goldilocks.toZMod
          (W ⟨natOfBits a, natOfBits_lt a⟩ ⟨b0.toNat + 2 * b1.toNat, by cases b0 <;> cases b1 <;> decide⟩ c)) := by
      intro b0 b1 a
      rw [hcolAt b0 b1 a c]
      have h0 : e (b0, b1, a) ⟨0, by omega⟩ = b0 := rfl
      have h1 : e (b0, b1, a) ⟨1, by omega⟩ = b1 := rfl
      have htail : (fun i : Fin (m - 2) => bitF (F := Fp5Model) (e (b0, b1, a) ⟨i.val + 2, by omega⟩)) =
          fun i => bitF (a i) := funext fun i => by simp [e]
      rw [h0, h1, htail]
    simp_rw [hev, hinner]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    unfold foldQuadM eqBitM
    simp only [Bool.toNat_false, Bool.toNat_true, bitF_false, bitF_true]
    have hb0 : (⟨0 + 2 * 0, by decide⟩ : Fin 4) = 0 := rfl
    have hb1 : (⟨1 + 2 * 0, by decide⟩ : Fin 4) = 1 := rfl
    have hb2 : (⟨0 + 2 * 1, by decide⟩ : Fin 4) = 2 := rfl
    have hb3 : (⟨1 + 2 * 1, by decide⟩ : Fin 4) = 3 := rfl
    rw [hb0, hb1, hb2, hb3]
    ring
  -- Helper: bank-2 / bank-3 shifted sum for any routing kernel `(eqPi, piFn)`
  have hShiftSum : ∀ (bank0 bank1 : Bool) (c : Fin 20)
      (eqPi : (Fin (m - 2) → Fp5Model) → (Fin (m - 2) → Fp5Model) → Fp5Model)
      (hLin : ∀ y, IsMultilinear (fun z => eqPi z y))
      (piFn : Nat → Nat → Nat × Nat)
      (hBool : ∀ z b : Fin (m - 2) → Bool,
        eqPi (fun i => bitF (z i)) (fun i => bitF (b i)) =
          if natOfBits z / 4 ≠ 0 ∧
             natOfBits b = macroIdx (piFn (natOfBits z / 4) (natOfBits z % 4)).1
                                    (piFn (natOfBits z / 4) (natOfBits z % 4)).2
          then 1 else 0)
      (hLt : ∀ h L, h ≠ 0 → L < 4 → 4 * h + L < 2 ^ (m - 2) →
        macroIdx (piFn h L).1 (piFn h L).2 < 2 ^ (m - 2)),
      (∑ x : Fin m → Bool,
        ((if bank0 then bitF (x ⟨0, by omega⟩) else 1 - bitF (x ⟨0, by omega⟩)) *
         (if bank1 then bitF (x ⟨1, by omega⟩) else 1 - bitF (x ⟨1, by omega⟩)) *
         eqPi zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
        Multilinear.mleEval (colTableOfTrace (by omega) W c) (fun i => bitF (x i))) =
      Multilinear.mleEval (fun z : Fin (m - 2) → Bool =>
        if natOfBits z / 4 = 0 then 0
        else
          let idx := macroIdx (piFn (natOfBits z / 4) (natOfBits z % 4)).1
                              (piFn (natOfBits z / 4) (natOfBits z % 4)).2
          Fp5Model.embedHom (Goldilocks.toZMod
            (traceToNat W idx ⟨bank0.toNat + 2 * bank1.toNat, by cases bank0 <;> cases bank1 <;> decide⟩ c))) zHi := by
    intro bank0 bank1 c eqPi hLin piFn hBool hLt
    refine (Equiv.sum_comp e _).symm.trans ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hstep : ∀ (b0 b1 : Bool),
        (∑ a : Fin (m - 2) → Bool,
          ((if bank0 then bitF (e (b0, b1, a) ⟨0, by omega⟩) else 1 - bitF (e (b0, b1, a) ⟨0, by omega⟩)) *
           (if bank1 then bitF (e (b0, b1, a) ⟨1, by omega⟩) else 1 - bitF (e (b0, b1, a) ⟨1, by omega⟩)) *
           eqPi zHi (fun i => bitF (e (b0, b1, a) ⟨i.val + 2, by omega⟩))) *
          Multilinear.mleEval (colTableOfTrace (by omega) W c) (fun i => bitF (e (b0, b1, a) i))) =
        if b0 = bank0 ∧ b1 = bank1 then
          ∑ a : Fin (m - 2) → Bool, eqPi zHi (fun i => bitF (a i)) *
            Fp5Model.embedHom (Goldilocks.toZMod
              (W ⟨natOfBits a, natOfBits_lt a⟩ ⟨bank0.toNat + 2 * bank1.toNat, by cases bank0 <;> cases bank1 <;> decide⟩ c))
        else 0 := fun b0 b1 => by
      have hind : (if bank0 then bitF (F := Fp5Model) b0 else 1 - bitF b0) *
          (if bank1 then bitF b1 else 1 - bitF b1) = if b0 = bank0 ∧ b1 = bank1 then 1 else 0 := by
        cases bank0 <;> cases bank1 <;> cases b0 <;> cases b1 <;> simp [bitF]
      have hterm : ∀ a : Fin (m - 2) → Bool,
          ((if bank0 then bitF (e (b0, b1, a) ⟨0, by omega⟩) else 1 - bitF (e (b0, b1, a) ⟨0, by omega⟩)) *
           (if bank1 then bitF (e (b0, b1, a) ⟨1, by omega⟩) else 1 - bitF (e (b0, b1, a) ⟨1, by omega⟩)) *
           eqPi zHi (fun i => bitF (e (b0, b1, a) ⟨i.val + 2, by omega⟩))) *
          Multilinear.mleEval (colTableOfTrace (by omega) W c) (fun i => bitF (e (b0, b1, a) i)) =
          (if b0 = bank0 ∧ b1 = bank1 then 1 else 0) *
            (eqPi zHi (fun i => bitF (a i)) *
              Fp5Model.embedHom (Goldilocks.toZMod
                (W ⟨natOfBits a, natOfBits_lt a⟩ ⟨b0.toNat + 2 * b1.toNat, by cases b0 <;> cases b1 <;> decide⟩ c))) := fun a => by
        rw [hcolAt b0 b1 a c]
        have h0 : e (b0, b1, a) ⟨0, by omega⟩ = b0 := rfl
        have h1 : e (b0, b1, a) ⟨1, by omega⟩ = b1 := rfl
        have htail : (fun i : Fin (m - 2) => bitF (F := Fp5Model) (e (b0, b1, a) ⟨i.val + 2, by omega⟩)) =
            fun i => bitF (a i) := funext fun i => by simp [e]
        rw [h0, h1, htail, hind]; ring
      simp_rw [hterm]
      by_cases hb : b0 = bank0 ∧ b1 = bank1
      · rcases hb with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, one_mul]
      · simp [hb]
    simp_rw [hstep]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hpick :
        ((if true = bank0 ∧ true = bank1 then
            ∑ a : Fin (m - 2) → Bool, eqPi zHi (fun i => bitF (a i)) *
              Fp5Model.embedHom (Goldilocks.toZMod
                (W ⟨natOfBits a, natOfBits_lt a⟩ ⟨bank0.toNat + 2 * bank1.toNat, by cases bank0 <;> cases bank1 <;> decide⟩ c))
          else 0) +
         (if true = bank0 ∧ false = bank1 then
            ∑ a : Fin (m - 2) → Bool, eqPi zHi (fun i => bitF (a i)) *
              Fp5Model.embedHom (Goldilocks.toZMod
                (W ⟨natOfBits a, natOfBits_lt a⟩ ⟨bank0.toNat + 2 * bank1.toNat, by cases bank0 <;> cases bank1 <;> decide⟩ c))
          else 0)) +
        ((if false = bank0 ∧ true = bank1 then
            ∑ a : Fin (m - 2) → Bool, eqPi zHi (fun i => bitF (a i)) *
              Fp5Model.embedHom (Goldilocks.toZMod
                (W ⟨natOfBits a, natOfBits_lt a⟩ ⟨bank0.toNat + 2 * bank1.toNat, by cases bank0 <;> cases bank1 <;> decide⟩ c))
          else 0) +
         (if false = bank0 ∧ false = bank1 then
            ∑ a : Fin (m - 2) → Bool, eqPi zHi (fun i => bitF (a i)) *
              Fp5Model.embedHom (Goldilocks.toZMod
                (W ⟨natOfBits a, natOfBits_lt a⟩ ⟨bank0.toNat + 2 * bank1.toNat, by cases bank0 <;> cases bank1 <;> decide⟩ c))
          else 0)) =
        ∑ a : Fin (m - 2) → Bool, eqPi zHi (fun i => bitF (a i)) *
          Fp5Model.embedHom (Goldilocks.toZMod
            (W ⟨natOfBits a, natOfBits_lt a⟩ ⟨bank0.toNat + 2 * bank1.toNat, by cases bank0 <;> cases bank1 <;> decide⟩ c)) := by
      cases bank0 <;> cases bank1 <;> simp
    rw [hpick, sum_eqPi_eq_mleShift (by omega) eqPi hLin piFn hBool hLt
      (f := fun g => Fp5Model.embedHom (Goldilocks.toZMod
        (W g ⟨bank0.toNat + 2 * bank1.toNat, by cases bank0 <;> cases bank1 <;> decide⟩ c)))]
    congr 1; funext z
    by_cases hh0 : natOfBits z / 4 = 0
    · simp [hh0]
    · simp only [hh0, ↓reduceIte, traceToNat]
      by_cases hlt :
          macroIdx (piFn (natOfBits z / 4) (natOfBits z % 4)).1
                   (piFn (natOfBits z / 4) (natOfBits z % 4)).2 < 2 ^ (m - 2)
      · simp only [hlt, ↓reduceDIte]
      · simp only [hlt, ↓reduceDIte, gl_toZMod_zero, map_zero]
  have hpiALt : ∀ h L, h ≠ 0 → L < 4 → 4 * h + L < 2 ^ (m - 2) →
      macroIdx (piA h L).1 (piA h L).2 < 2 ^ (m - 2) := fun h L _ _ hlt => by
    simp only [macroIdx, piA]; omega
  have hpiBLt : ∀ h L, h ≠ 0 → L < 4 → 4 * h + L < 2 ^ (m - 2) →
      macroIdx (piB h L).1 (piB h L).2 < 2 ^ (m - 2) := fun h L hne _ hlt => by
    simp only [macroIdx, piB]
    have h4 : (if h % 2 == 0 then (L + 1) % 4 else (L + 3) % 4) < 4 := by
      split_ifs <;> exact Nat.mod_lt _ (by decide)
    omega
  have hpiCLt : ∀ h L, h ≠ 0 → L < 4 → 4 * h + L < 2 ^ (m - 2) →
      macroIdx (piC h L).1 (piC h L).2 < 2 ^ (m - 2) := fun h L hne hL hlt => by
    simp only [macroIdx, piC]
    have h4 : L ^^^ 2 < 4 := by interval_cases L <;> decide
    omega
  have hpiDLt : ∀ h L, h ≠ 0 → L < 4 → 4 * h + L < 2 ^ (m - 2) →
      macroIdx (piD h L).1 (piD h L).2 < 2 ^ (m - 2) := fun h L hne _ hlt => by
    simp only [macroIdx, piD]
    have h4 : (if h % 2 == 0 then (L + 3) % 4 else (L + 1) % 4) < 4 := by
      split_ifs <;> exact Nat.mod_lt _ (by decide)
    omega
  -- Specialize `hShiftSum` to `aIn, bIn, cIn, dIn, sGPrev, sBInitPrev`
  have hAIn : ∀ j : Fin 8,
      (∑ x : Fin m → Bool,
        ((1 - bitF (x ⟨0, by omega⟩)) * bitF (x ⟨1, by omega⟩) *
         eqPiAM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
        Multilinear.mleEval (colTableOfTrace (by omega) W ⟨j.val, by omega⟩) (fun i => bitF (x i))) =
      (mleShiftIn W zHi).aIn j := fun j => by
    have h := hShiftSum false true ⟨j.val, by omega⟩ (eqPiAM (by omega))
      (eqPiAM_isMultilinear_left (by omega)) piA
      (fun z b => (eqPi_bool_indicator (by omega) z b).1) hpiALt
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true] at h
    rw [h]; unfold mleShiftIn; congr 1; funext z
    by_cases hh0 : natOfBits z / 4 = 0 <;> simp [hh0, shiftInAtModel, shiftInAt, Goldilocks.toZMod_zero, map_zero]
  have hBIn : ∀ j : Fin 8,
      (∑ x : Fin m → Bool,
        (bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
         eqPiBM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
        Multilinear.mleEval (colTableOfTrace (by omega) W ⟨j.val, by omega⟩) (fun i => bitF (x i))) =
      (mleShiftIn W zHi).bIn j := fun j => by
    have h := hShiftSum true true ⟨j.val, by omega⟩ (eqPiBM (by omega))
      (eqPiBM_isMultilinear_left (by omega)) piB
      (fun z b => (eqPi_bool_indicator (by omega) z b).2.1) hpiBLt
    simp only [↓reduceIte, Bool.toNat_true] at h
    rw [h]; unfold mleShiftIn; congr 1; funext z
    by_cases hh0 : natOfBits z / 4 = 0 <;> simp [hh0, shiftInAtModel, shiftInAt, Goldilocks.toZMod_zero, map_zero]
  have hCIn : ∀ j : Fin 8,
      (∑ x : Fin m → Bool,
        ((1 - bitF (x ⟨0, by omega⟩)) * bitF (x ⟨1, by omega⟩) *
         eqPiCM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
        Multilinear.mleEval (colTableOfTrace (by omega) W ⟨8 + j.val, by omega⟩) (fun i => bitF (x i))) =
      (mleShiftIn W zHi).cIn j := fun j => by
    have h := hShiftSum false true ⟨8 + j.val, by omega⟩ (eqPiCM (by omega))
      (eqPiCM_isMultilinear_left (by omega)) piC
      (fun z b => (eqPi_bool_indicator (by omega) z b).2.2.1) hpiCLt
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true] at h
    rw [h]; unfold mleShiftIn; congr 1; funext z
    by_cases hh0 : natOfBits z / 4 = 0 <;> simp [hh0, shiftInAtModel, shiftInAt, Goldilocks.toZMod_zero, map_zero]
  have hDIn : ∀ j : Fin 8,
      (∑ x : Fin m → Bool,
        (bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
         eqPiDM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
        Multilinear.mleEval (colTableOfTrace (by omega) W ⟨8 + j.val, by omega⟩) (fun i => bitF (x i))) =
      (mleShiftIn W zHi).dIn j := fun j => by
    have h := hShiftSum true true ⟨8 + j.val, by omega⟩ (eqPiDM (by omega))
      (eqPiDM_isMultilinear_left (by omega)) piD
      (fun z b => (eqPi_bool_indicator (by omega) z b).2.2.2) hpiDLt
    simp only [↓reduceIte, Bool.toNat_true] at h
    rw [h]; unfold mleShiftIn; congr 1; funext z
    by_cases hh0 : natOfBits z / 4 = 0 <;> simp [hh0, shiftInAtModel, shiftInAt, Goldilocks.toZMod_zero, map_zero]
  have hSG0 := hShiftSum true true 16 (eqPiAM (by omega)) (eqPiAM_isMultilinear_left (by omega)) piA
    (fun z b => (eqPi_bool_indicator (by omega) z b).1) hpiALt
  have hSG1 := hShiftSum true true 16 (eqPiBM (by omega)) (eqPiBM_isMultilinear_left (by omega)) piB
    (fun z b => (eqPi_bool_indicator (by omega) z b).2.1) hpiBLt
  have hSG2 := hShiftSum true true 16 (eqPiCM (by omega)) (eqPiCM_isMultilinear_left (by omega)) piC
    (fun z b => (eqPi_bool_indicator (by omega) z b).2.2.1) hpiCLt
  have hSG3 := hShiftSum true true 16 (eqPiDM (by omega)) (eqPiDM_isMultilinear_left (by omega)) piD
    (fun z b => (eqPi_bool_indicator (by omega) z b).2.2.2) hpiDLt
  have hBI0 := hShiftSum true true 17 (eqPiAM (by omega)) (eqPiAM_isMultilinear_left (by omega)) piA
    (fun z b => (eqPi_bool_indicator (by omega) z b).1) hpiALt
  have hBI1 := hShiftSum true true 17 (eqPiBM (by omega)) (eqPiBM_isMultilinear_left (by omega)) piB
    (fun z b => (eqPi_bool_indicator (by omega) z b).2.1) hpiBLt
  have hBI2 := hShiftSum true true 17 (eqPiCM (by omega)) (eqPiCM_isMultilinear_left (by omega)) piC
    (fun z b => (eqPi_bool_indicator (by omega) z b).2.2.1) hpiCLt
  have hBI3 := hShiftSum true true 17 (eqPiDM (by omega)) (eqPiDM_isMultilinear_left (by omega)) piD
    (fun z b => (eqPi_bool_indicator (by omega) z b).2.2.2) hpiDLt
  -- Expand `shiftBatchIntegrand` and collect terms across the 20 columns!
  have hsplit20 : ∀ f : Fin 20 → Fp5Model,
      (∑ c : Fin 20, f c) =
      (∑ c : Fin 8, f ⟨c.val, by omega⟩) + (∑ c : Fin 8, f ⟨8 + c.val, by omega⟩) +
      f 16 + f 17 + f 18 + f 19 := fun f => by
    have h1 : (∑ c : Fin 20, f c) = (∑ c : Fin 16, f ⟨c.val, by omega⟩) + f 16 + f 17 + f 18 + f 19 := by
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rfl
    have h2 : (∑ c : Fin 16, f ⟨c.val, by omega⟩) =
        (∑ c : Fin 8, f ⟨c.val, by omega⟩) + (∑ c : Fin 8, f ⟨8 + c.val, by omega⟩) := by
      rw [← Equiv.sum_comp (finSumFinEquiv (m := 8) (n := 8)), Fintype.sum_sum_type]
      rfl
    rw [h1, h2]
  unfold shiftBatchIntegrand shiftBatchWeightsM shiftBatchTargetM
  simp only [Finset.sum_add_distrib]
  -- Distribute weights over sums and swap `∑ x` inside `∑ c`
  have htermA :
      (∑ x : Fin m → Bool,
        (eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
            eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
          muA * ((1 - bitF (x ⟨0, by omega⟩)) * bitF (x ⟨1, by omega⟩) *
            eqPiAM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) +
          muB * (bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiBM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)))) *
        ∑ c : Fin 8, gammaSh ^ c.val *
          Multilinear.mleEval (colTableOfTrace (by omega) W ⟨c.val, by omega⟩) (fun i => bitF (x i))) =
      (∑ c : Fin 8, gammaSh ^ c.val *
        foldQuadM (mleMacroRow W zHi 0 ⟨c.val, by omega⟩) (mleMacroRow W zHi 1 ⟨c.val, by omega⟩)
                  (mleMacroRow W zHi 2 ⟨c.val, by omega⟩) (mleMacroRow W zHi 3 ⟨c.val, by omega⟩) z0 z1) +
      (∑ c : Fin 8, gammaSh ^ c.val * (muA * (mleShiftIn W zHi).aIn c + muB * (mleShiftIn W zHi).bIn c)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hexp : ∀ x : Fin m → Bool,
        (eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
            eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
          muA * ((1 - bitF (x ⟨0, by omega⟩)) * bitF (x ⟨1, by omega⟩) *
            eqPiAM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) +
          muB * (bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiBM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)))) *
        (gammaSh ^ c.val * Multilinear.mleEval (colTableOfTrace (by omega) W ⟨c.val, by omega⟩) (fun i => bitF (x i))) =
        gammaSh ^ c.val *
          ((eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
            eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W ⟨c.val, by omega⟩) (fun i => bitF (x i))) +
        gammaSh ^ c.val * muA *
          (((1 - bitF (x ⟨0, by omega⟩)) * bitF (x ⟨1, by omega⟩) *
            eqPiAM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W ⟨c.val, by omega⟩) (fun i => bitF (x i))) +
        gammaSh ^ c.val * muB *
          ((bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiBM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W ⟨c.val, by omega⟩) (fun i => bitF (x i))) :=
      fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hBaseSum ⟨c.val, by omega⟩, hAIn c, hBIn c]; ring
  have htermB :
      (∑ x : Fin m → Bool,
        (eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
            eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
          muC * ((1 - bitF (x ⟨0, by omega⟩)) * bitF (x ⟨1, by omega⟩) *
            eqPiCM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) +
          muD * (bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiDM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)))) *
        ∑ c : Fin 8, gammaSh ^ (8 + c.val) *
          Multilinear.mleEval (colTableOfTrace (by omega) W ⟨8 + c.val, by omega⟩) (fun i => bitF (x i))) =
      (∑ c : Fin 8, gammaSh ^ (8 + c.val) *
        foldQuadM (mleMacroRow W zHi 0 ⟨8 + c.val, by omega⟩) (mleMacroRow W zHi 1 ⟨8 + c.val, by omega⟩)
                  (mleMacroRow W zHi 2 ⟨8 + c.val, by omega⟩) (mleMacroRow W zHi 3 ⟨8 + c.val, by omega⟩) z0 z1) +
      (∑ c : Fin 8, gammaSh ^ (8 + c.val) * (muC * (mleShiftIn W zHi).cIn c + muD * (mleShiftIn W zHi).dIn c)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hexp : ∀ x : Fin m → Bool,
        (eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
            eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
          muC * ((1 - bitF (x ⟨0, by omega⟩)) * bitF (x ⟨1, by omega⟩) *
            eqPiCM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) +
          muD * (bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiDM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)))) *
        (gammaSh ^ (8 + c.val) * Multilinear.mleEval (colTableOfTrace (by omega) W ⟨8 + c.val, by omega⟩) (fun i => bitF (x i))) =
        gammaSh ^ (8 + c.val) *
          ((eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
            eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W ⟨8 + c.val, by omega⟩) (fun i => bitF (x i))) +
        gammaSh ^ (8 + c.val) * muC *
          (((1 - bitF (x ⟨0, by omega⟩)) * bitF (x ⟨1, by omega⟩) *
            eqPiCM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W ⟨8 + c.val, by omega⟩) (fun i => bitF (x i))) +
        gammaSh ^ (8 + c.val) * muD *
          ((bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiDM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W ⟨8 + c.val, by omega⟩) (fun i => bitF (x i))) :=
      fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hBaseSum ⟨8 + c.val, by omega⟩, hCIn c, hDIn c]; ring
  have htermS :
      (∑ x : Fin m → Bool,
        (eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
            eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
          bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            (muA * eqPiAM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
             muB * eqPiBM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
             (muC * eqPiCM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
              muD * eqPiDM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))))) *
        (gammaSh ^ 16 * Multilinear.mleEval (colTableOfTrace (by omega) W 16) (fun i => bitF (x i)) +
         gammaSh ^ 17 * Multilinear.mleEval (colTableOfTrace (by omega) W 17) (fun i => bitF (x i)))) =
      gammaSh ^ 16 * foldQuadM (mleMacroRow W zHi 0 16) (mleMacroRow W zHi 1 16)
                               (mleMacroRow W zHi 2 16) (mleMacroRow W zHi 3 16) z0 z1 +
      gammaSh ^ 17 * foldQuadM (mleMacroRow W zHi 0 17) (mleMacroRow W zHi 1 17)
                               (mleMacroRow W zHi 2 17) (mleMacroRow W zHi 3 17) z0 z1 +
      gammaSh ^ 16 * ((muA * (mleShiftIn W zHi).sGPrev 0 + muB * (mleShiftIn W zHi).sGPrev 1) +
                      (muC * (mleShiftIn W zHi).sGPrev 2 + muD * (mleShiftIn W zHi).sGPrev 3)) +
      gammaSh ^ 17 * ((muA * (mleShiftIn W zHi).sBInitPrev 0 + muB * (mleShiftIn W zHi).sBInitPrev 1) +
                      (muC * (mleShiftIn W zHi).sBInitPrev 2 + muD * (mleShiftIn W zHi).sBInitPrev 3)) := by
    have hexp : ∀ x : Fin m → Bool,
        (eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
            eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
          bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            (muA * eqPiAM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
             muB * eqPiBM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
             (muC * eqPiCM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩)) +
              muD * eqPiDM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))))) *
        (gammaSh ^ 16 * Multilinear.mleEval (colTableOfTrace (by omega) W 16) (fun i => bitF (x i)) +
         gammaSh ^ 17 * Multilinear.mleEval (colTableOfTrace (by omega) W 17) (fun i => bitF (x i))) =
        gammaSh ^ 16 * ((eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
            eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W 16) (fun i => bitF (x i))) +
        gammaSh ^ 17 * ((eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
            eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W 17) (fun i => bitF (x i))) +
        gammaSh ^ 16 * muA * ((bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiAM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W 16) (fun i => bitF (x i))) +
        gammaSh ^ 16 * muB * ((bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiBM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W 16) (fun i => bitF (x i))) +
        gammaSh ^ 16 * muC * ((bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiCM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W 16) (fun i => bitF (x i))) +
        gammaSh ^ 16 * muD * ((bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiDM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W 16) (fun i => bitF (x i))) +
        gammaSh ^ 17 * muA * ((bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiAM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W 17) (fun i => bitF (x i))) +
        gammaSh ^ 17 * muB * ((bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiBM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W 17) (fun i => bitF (x i))) +
        gammaSh ^ 17 * muC * ((bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiCM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W 17) (fun i => bitF (x i))) +
        gammaSh ^ 17 * muD * ((bitF (x ⟨0, by omega⟩) * bitF (x ⟨1, by omega⟩) *
            eqPiDM (by omega) zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
            Multilinear.mleEval (colTableOfTrace (by omega) W 17) (fun i => bitF (x i))) := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hBaseSum 16, hBaseSum 17]
    simp only [↓reduceIte, Bool.toNat_true] at hSG0 hSG1 hSG2 hSG3 hBI0 hBI1 hBI2 hBI3
    have hfin3 : (⟨1 + 2 * 1, by omega⟩ : Fin 4) = 3 := rfl
    simp only [hfin3] at hSG0 hSG1 hSG2 hSG3 hBI0 hBI1 hBI2 hBI3
    rw [hSG0, hSG1, hSG2, hSG3, hBI0, hBI1, hBI2, hBI3]
    have hMkPrev : ∀ (f : ShiftIn Goldilocks → Goldilocks) (col : Fin 20) (piFn : Nat → Nat → Nat × Nat),
        (∀ h L, f (shiftInAt (traceToNat W) h L) =
          if h = 0 then Goldilocks.zero
          else traceToNat W (macroIdx (piFn h L).1 (piFn h L).2) 3 col) →
        Multilinear.mleEval (fun z : Fin (m - 2) → Bool =>
            Fp5Model.embedHom (Goldilocks.toZMod (f (shiftInAt (traceToNat W) (natOfBits z / 4) (natOfBits z % 4))))) zHi =
          Multilinear.mleEval (fun z : Fin (m - 2) → Bool =>
            if natOfBits z / 4 = 0 then 0
            else Fp5Model.embedHom (Goldilocks.toZMod
              (traceToNat W (macroIdx (piFn (natOfBits z / 4) (natOfBits z % 4)).1
                                      (piFn (natOfBits z / 4) (natOfBits z % 4)).2) 3 col))) zHi := by
      intro f col piFn hf
      congr 1; funext z
      rw [hf]
      by_cases hh0 : natOfBits z / 4 = 0
      · simp [hh0, gl_toZMod_zero, map_zero]
      · simp [hh0]
    have hSG0' := hMkPrev (fun s => s.sGPrev 0) 16 piA (fun h L => by by_cases hh : h = 0 <;> simp [hh, shiftInAt, selG] <;> rfl)
    have hSG1' := hMkPrev (fun s => s.sGPrev 1) 16 piB (fun h L => by by_cases hh : h = 0 <;> simp [hh, shiftInAt, selG] <;> rfl)
    have hSG2' := hMkPrev (fun s => s.sGPrev 2) 16 piC (fun h L => by by_cases hh : h = 0 <;> simp [hh, shiftInAt, selG] <;> rfl)
    have hSG3' := hMkPrev (fun s => s.sGPrev 3) 16 piD (fun h L => by by_cases hh : h = 0 <;> simp [hh, shiftInAt, selG]; rfl)
    have hBI0' := hMkPrev (fun s => s.sBInitPrev 0) 17 piA (fun h L => by by_cases hh : h = 0 <;> simp [hh, shiftInAt, selBInit] <;> rfl)
    have hBI1' := hMkPrev (fun s => s.sBInitPrev 1) 17 piB (fun h L => by by_cases hh : h = 0 <;> simp [hh, shiftInAt, selBInit] <;> rfl)
    have hBI2' := hMkPrev (fun s => s.sBInitPrev 2) 17 piC (fun h L => by by_cases hh : h = 0 <;> simp [hh, shiftInAt, selBInit] <;> rfl)
    have hBI3' := hMkPrev (fun s => s.sBInitPrev 3) 17 piD (fun h L => by by_cases hh : h = 0 <;> simp [hh, shiftInAt, selBInit]; rfl)
    unfold mleShiftIn shiftInAtModel
    dsimp only
    rw [hSG0', hSG1', hSG2', hSG3', hBI0', hBI1', hBI2', hBI3']
    ring
  have htermC :
      (∑ x : Fin m → Bool,
        (eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
          eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
        (gammaSh ^ 18 * Multilinear.mleEval (colTableOfTrace (by omega) W 18) (fun i => bitF (x i)) +
         gammaSh ^ 19 * Multilinear.mleEval (colTableOfTrace (by omega) W 19) (fun i => bitF (x i)))) =
      gammaSh ^ 18 * foldQuadM (mleMacroRow W zHi 0 18) (mleMacroRow W zHi 1 18)
                               (mleMacroRow W zHi 2 18) (mleMacroRow W zHi 3 18) z0 z1 +
      gammaSh ^ 19 * foldQuadM (mleMacroRow W zHi 0 19) (mleMacroRow W zHi 1 19)
                               (mleMacroRow W zHi 2 19) (mleMacroRow W zHi 3 19) z0 z1 := by
    have hexp : ∀ x : Fin m → Bool,
        (eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
          eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
        (gammaSh ^ 18 * Multilinear.mleEval (colTableOfTrace (by omega) W 18) (fun i => bitF (x i)) +
         gammaSh ^ 19 * Multilinear.mleEval (colTableOfTrace (by omega) W 19) (fun i => bitF (x i))) =
        gammaSh ^ 18 * ((eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
          eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
          Multilinear.mleEval (colTableOfTrace (by omega) W 18) (fun i => bitF (x i))) +
        gammaSh ^ 19 * ((eqBitM z0 (bitF (x ⟨0, by omega⟩)) * eqBitM z1 (bitF (x ⟨1, by omega⟩)) *
          eqPoly zHi (fun i => bitF (x ⟨i.val + 2, by omega⟩))) *
          Multilinear.mleEval (colTableOfTrace (by omega) W 19) (fun i => bitF (x i))) := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hBaseSum 18, hBaseSum 19]
  rw [htermA, htermB, htermS, htermC]
  unfold shiftBatchInitialClaimM
  rw [hsplit20, Finset.sum_add_distrib]
  have hv16 : (16 : Fin 20).val = 16 := rfl
  have hv17 : (17 : Fin 20).val = 17 := rfl
  have hv18 : (18 : Fin 20).val = 18 := rfl
  have hv19 : (19 : Fin 20).val = 19 := rfl
  dsimp only
  rw [hv16, hv17, hv18, hv19]
  ring

/-! ## 4. Reverse-Causal Peeling of `(gammaSh, muD, muC, muB, muA, (z0, z1))` (All `120` Slots) -/

/-- The 20 column discrepancies `D_c(Δw, ΔsIn, z0, z1, muA, muB, muC, muD)` folded by `gammaSh^c`
in `shiftBatchInitialClaimM w sIn - shiftBatchInitialClaimM wTrue sInTrue`. -/
def shiftColDiscrepancy (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 muA muB muC muD : Fp5Model) (c : Fin 20) : Fp5Model :=
  let fq := foldQuadM (Δw 0 c) (Δw 1 c) (Δw 2 c) (Δw 3 c) z0 z1
  if h8 : c.val < 8 then
    fq + muA * Δs.aIn ⟨c.val, h8⟩ + muB * Δs.bIn ⟨c.val, h8⟩
  else if h16 : c.val < 16 then
    fq + muC * Δs.cIn ⟨c.val - 8, by omega⟩ + muD * Δs.dIn ⟨c.val - 8, by omega⟩
  else if c.val = 16 then
    fq + muA * Δs.sGPrev 0 + muB * Δs.sGPrev 1 + muC * Δs.sGPrev 2 + muD * Δs.sGPrev 3
  else if c.val = 17 then
    fq + muA * Δs.sBInitPrev 0 + muB * Δs.sBInitPrev 1 + muC * Δs.sBInitPrev 2 + muD * Δs.sBInitPrev 3
  else
    fq

/-- Componentwise difference of two `MacroRow Fp5Model`s. -/
def macroRowSub (w₁ w₂ : MacroRow Fp5Model) : MacroRow Fp5Model :=
  fun b c => w₁ b c - w₂ b c

/-- Componentwise difference of two `ShiftIn Fp5Model`s. -/
def shiftInSub (s₁ s₂ : ShiftIn Fp5Model) : ShiftIn Fp5Model where
  aIn j := s₁.aIn j - s₂.aIn j
  cIn j := s₁.cIn j - s₂.cIn j
  bIn j := s₁.bIn j - s₂.bIn j
  dIn j := s₁.dIn j - s₂.dIn j
  sGPrev r := s₁.sGPrev r - s₂.sGPrev r
  sBInitPrev r := s₁.sBInitPrev r - s₂.sBInitPrev r

theorem shiftBatchInitialClaimM_sub_eq_residualsPoly
    (w₁ w₂ : MacroRow Fp5Model) (s₁ s₂ : ShiftIn Fp5Model)
    (z0 z1 muA muB muC muD gammaSh : Fp5Model) :
    shiftBatchInitialClaimM w₁ s₁ z0 z1 muA muB muC muD gammaSh -
    shiftBatchInitialClaimM w₂ s₂ z0 z1 muA muB muC muD gammaSh =
    (residualsPoly ((List.finRange 20).map
      (shiftColDiscrepancy (macroRowSub w₁ w₂) (shiftInSub s₁ s₂) z0 z1 muA muB muC muD))).eval gammaSh := by
  have hpoly : ∀ (f : Fin 20 → Fp5Model),
      (residualsPoly ((List.finRange 20).map f)).eval gammaSh =
      ∑ c : Fin 20, gammaSh ^ c.val * f c := fun f => by
    have hgo : ∀ (n : ℕ) (g : Fin n → Fp5Model),
        (residualsPoly ((List.finRange n).map g)).eval gammaSh =
        ∑ c : Fin n, gammaSh ^ c.val * g c := fun n => by
      induction n with
      | zero => intro g; simp [residualsPoly]
      | succ n ih =>
        intro g
        simp only [List.finRange_succ, List.map_cons, List.map_map, residualsPoly,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
        rw [ih (g ∘ Fin.succ), Fin.sum_univ_succ, Finset.mul_sum]
        simp only [Function.comp_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ']
        congr 1
        refine Finset.sum_congr rfl fun c _ => by ring
    exact hgo 20 f
  rw [hpoly]
  have hsplit20 : ∀ f : Fin 20 → Fp5Model,
      (∑ c : Fin 20, f c) =
      (∑ c : Fin 8, f ⟨c.val, by omega⟩) + (∑ c : Fin 8, f ⟨8 + c.val, by omega⟩) +
      f 16 + f 17 + f 18 + f 19 := fun f => by
    have h1 : (∑ c : Fin 20, f c) = (∑ c : Fin 16, f ⟨c.val, by omega⟩) + f 16 + f 17 + f 18 + f 19 := by
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]; rfl
    have h2 : (∑ c : Fin 16, f ⟨c.val, by omega⟩) =
        (∑ c : Fin 8, f ⟨c.val, by omega⟩) + (∑ c : Fin 8, f ⟨8 + c.val, by omega⟩) := by
      rw [← Equiv.sum_comp (finSumFinEquiv (m := 8) (n := 8)), Fintype.sum_sum_type]; rfl
    rw [h1, h2]
  unfold shiftBatchInitialClaimM
  rw [hsplit20 (fun c => gammaSh ^ c.val * foldQuadM (w₁ 0 c) (w₁ 1 c) (w₁ 2 c) (w₁ 3 c) z0 z1),
      hsplit20 (fun c => gammaSh ^ c.val * foldQuadM (w₂ 0 c) (w₂ 1 c) (w₂ 2 c) (w₂ 3 c) z0 z1),
      hsplit20 (fun c => gammaSh ^ c.val * shiftColDiscrepancy (macroRowSub w₁ w₂) (shiftInSub s₁ s₂) z0 z1 muA muB muC muD c)]
  have hfqSub : ∀ c : Fin 20,
      foldQuadM (macroRowSub w₁ w₂ 0 c) (macroRowSub w₁ w₂ 1 c)
                (macroRowSub w₁ w₂ 2 c) (macroRowSub w₁ w₂ 3 c) z0 z1 =
      foldQuadM (w₁ 0 c) (w₁ 1 c) (w₁ 2 c) (w₁ 3 c) z0 z1 -
      foldQuadM (w₂ 0 c) (w₂ 1 c) (w₂ 2 c) (w₂ 3 c) z0 z1 := fun c => by
    unfold foldQuadM macroRowSub; ring
  have hA : (∑ c : Fin 8, gammaSh ^ c.val * shiftColDiscrepancy (macroRowSub w₁ w₂) (shiftInSub s₁ s₂) z0 z1 muA muB muC muD ⟨c.val, by omega⟩) =
      (∑ c : Fin 8, gammaSh ^ c.val * foldQuadM (w₁ 0 ⟨c.val, by omega⟩) (w₁ 1 ⟨c.val, by omega⟩)
          (w₁ 2 ⟨c.val, by omega⟩) (w₁ 3 ⟨c.val, by omega⟩) z0 z1) -
      (∑ c : Fin 8, gammaSh ^ c.val * foldQuadM (w₂ 0 ⟨c.val, by omega⟩) (w₂ 1 ⟨c.val, by omega⟩)
          (w₂ 2 ⟨c.val, by omega⟩) (w₂ 3 ⟨c.val, by omega⟩) z0 z1) +
      (∑ j : Fin 8, gammaSh ^ j.val * (muA * s₁.aIn j + muB * s₁.bIn j)) -
      (∑ j : Fin 8, gammaSh ^ j.val * (muA * s₂.aIn j + muB * s₂.bIn j)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold shiftColDiscrepancy
    simp only [c.isLt, ↓reduceDIte, hfqSub, shiftInSub]
    ring
  have hB : (∑ c : Fin 8, gammaSh ^ (8 + c.val) * shiftColDiscrepancy (macroRowSub w₁ w₂) (shiftInSub s₁ s₂) z0 z1 muA muB muC muD ⟨8 + c.val, by omega⟩) =
      (∑ c : Fin 8, gammaSh ^ (8 + c.val) * foldQuadM (w₁ 0 ⟨8 + c.val, by omega⟩) (w₁ 1 ⟨8 + c.val, by omega⟩)
          (w₁ 2 ⟨8 + c.val, by omega⟩) (w₁ 3 ⟨8 + c.val, by omega⟩) z0 z1) -
      (∑ c : Fin 8, gammaSh ^ (8 + c.val) * foldQuadM (w₂ 0 ⟨8 + c.val, by omega⟩) (w₂ 1 ⟨8 + c.val, by omega⟩)
          (w₂ 2 ⟨8 + c.val, by omega⟩) (w₂ 3 ⟨8 + c.val, by omega⟩) z0 z1) +
      (∑ j : Fin 8, gammaSh ^ (8 + j.val) * (muC * s₁.cIn j + muD * s₁.dIn j)) -
      (∑ j : Fin 8, gammaSh ^ (8 + j.val) * (muC * s₂.cIn j + muD * s₂.dIn j)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold shiftColDiscrepancy
    have hnot8 : ¬ (8 + c.val < 8) := by omega
    have hlt16 : 8 + c.val < 16 := by omega
    simp only [hnot8, hlt16, ↓reduceDIte, Nat.add_sub_cancel_left, hfqSub, shiftInSub]
    ring
  rw [hA, hB]
  have h16 : shiftColDiscrepancy (macroRowSub w₁ w₂) (shiftInSub s₁ s₂) z0 z1 muA muB muC muD 16 =
      foldQuadM (w₁ 0 16) (w₁ 1 16) (w₁ 2 16) (w₁ 3 16) z0 z1 -
      foldQuadM (w₂ 0 16) (w₂ 1 16) (w₂ 2 16) (w₂ 3 16) z0 z1 +
      muA * (s₁.sGPrev 0 - s₂.sGPrev 0) + muB * (s₁.sGPrev 1 - s₂.sGPrev 1) +
      muC * (s₁.sGPrev 2 - s₂.sGPrev 2) + muD * (s₁.sGPrev 3 - s₂.sGPrev 3) := by
    unfold shiftColDiscrepancy; simp [hfqSub, shiftInSub]
  have h17 : shiftColDiscrepancy (macroRowSub w₁ w₂) (shiftInSub s₁ s₂) z0 z1 muA muB muC muD 17 =
      foldQuadM (w₁ 0 17) (w₁ 1 17) (w₁ 2 17) (w₁ 3 17) z0 z1 -
      foldQuadM (w₂ 0 17) (w₂ 1 17) (w₂ 2 17) (w₂ 3 17) z0 z1 +
      muA * (s₁.sBInitPrev 0 - s₂.sBInitPrev 0) + muB * (s₁.sBInitPrev 1 - s₂.sBInitPrev 1) +
      muC * (s₁.sBInitPrev 2 - s₂.sBInitPrev 2) + muD * (s₁.sBInitPrev 3 - s₂.sBInitPrev 3) := by
    unfold shiftColDiscrepancy; simp [hfqSub, shiftInSub]
  have h18 : shiftColDiscrepancy (macroRowSub w₁ w₂) (shiftInSub s₁ s₂) z0 z1 muA muB muC muD 18 =
      foldQuadM (w₁ 0 18) (w₁ 1 18) (w₁ 2 18) (w₁ 3 18) z0 z1 -
      foldQuadM (w₂ 0 18) (w₂ 1 18) (w₂ 2 18) (w₂ 3 18) z0 z1 := by
    unfold shiftColDiscrepancy; simp [hfqSub]
  have h19 : shiftColDiscrepancy (macroRowSub w₁ w₂) (shiftInSub s₁ s₂) z0 z1 muA muB muC muD 19 =
      foldQuadM (w₁ 0 19) (w₁ 1 19) (w₁ 2 19) (w₁ 3 19) z0 z1 -
      foldQuadM (w₂ 0 19) (w₂ 1 19) (w₂ 2 19) (w₂ 3 19) z0 z1 := by
    unfold shiftColDiscrepancy; simp [hfqSub]
  rw [h16, h17, h18, h19, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hv16 : (16 : Fin 20).val = 16 := rfl
  have hv17 : (17 : Fin 20).val = 17 := rfl
  have hv18 : (18 : Fin 20).val = 18 := rfl
  have hv19 : (19 : Fin 20).val = 19 := rfl
  rw [hv16, hv17, hv18, hv19]
  ring

/-- **Explicit Causal Bad Event for the `120`-Slot Challenge Peeling (`BadShiftPeel`):**
Explicitly quantifies the 6 sequential reverse-causal Schwartz-Zippel events on
`(z0, z1), muA, muB, muC, muD, gammaSh` (total error `≤ 26 / p^5`!):
1. `BadGammaSh` (`≤ 20 / p^5`): some column discrepancy `D_c ≠ 0` yet `∑ γ^c D_c = 0`.
2. `BadMuD` (`≤ 1 / p^5`): some `muD`-coefficient in `(ΔdIn, ΔsGPrev 3, ΔsBInitPrev 3)` is nonzero,
   yet at the FIRST such column `c*`, `D_{c*} = 0`.
3. `BadMuC` (`≤ 1 / p^5`): all `muD`-coeffs are `0`, some `muC`-coeff is nonzero, yet at the FIRST such
   column `c*`, `D_{c*} = 0`.
4. `BadMuB` (`≤ 1 / p^5`): all `muC, muD`-coeffs are `0`, some `muB`-coeff is nonzero, yet at the FIRST
   such column `c*`, `D_{c*} = 0`.
5. `BadMuA` (`≤ 1 / p^5`): all `muB, muC, muD`-coeffs are `0`, some `muA`-coeff is nonzero, yet at the
   FIRST such column `c*`, `D_{c*} = 0`.
6. `BadZ01` (`≤ 2 / p^5`): all `Δs = 0`, some column `c` has `Δw · c ≠ 0`, yet at the FIRST such
   column `c*`, `foldQuadM (Δw · c*) z0 z1 = 0`. -/
def BadShiftGamma (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 muA muB muC muD gammaSh : Fp5Model) : Prop :=
  (∃ c : Fin 20, shiftColDiscrepancy Δw Δs z0 z1 muA muB muC muD c ≠ 0) ∧
  (residualsPoly ((List.finRange 20).map
    (shiftColDiscrepancy Δw Δs z0 z1 muA muB muC muD))).eval gammaSh = 0

/-- Canonical first failing column among a predicate `P : Fin 20 → Prop`. -/
noncomputable def firstFailCol (P : Fin 20 → Prop) (h : ∃ c : Fin 20, P c) : Fin 20 := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : n < 20, P ⟨n, hn⟩ := let ⟨c, hc⟩ := h; ⟨c.val, c.isLt, hc⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

private theorem firstFailCol_spec {P : Fin 20 → Prop} (h : ∃ c : Fin 20, P c) :
    P (firstFailCol P h) := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : n < 20, P ⟨n, hn⟩ := let ⟨c, hc⟩ := h; ⟨c.val, c.isLt, hc⟩
  exact (Nat.find_spec hex).2

/-- `muD` coefficient of column `c : Fin 20` in `shiftColDiscrepancy`. -/
def coeffMuD (Δs : ShiftIn Fp5Model) (c : Fin 20) : Fp5Model :=
  if h8 : c.val < 8 then 0
  else if h16 : c.val < 16 then Δs.dIn ⟨c.val - 8, by omega⟩
  else if c.val = 16 then Δs.sGPrev 3
  else if c.val = 17 then Δs.sBInitPrev 3
  else 0

/-- `muC` coefficient of column `c : Fin 20` in `shiftColDiscrepancy`. -/
def coeffMuC (Δs : ShiftIn Fp5Model) (c : Fin 20) : Fp5Model :=
  if h8 : c.val < 8 then 0
  else if h16 : c.val < 16 then Δs.cIn ⟨c.val - 8, by omega⟩
  else if c.val = 16 then Δs.sGPrev 2
  else if c.val = 17 then Δs.sBInitPrev 2
  else 0

/-- `muB` coefficient of column `c : Fin 20` in `shiftColDiscrepancy`. -/
def coeffMuB (Δs : ShiftIn Fp5Model) (c : Fin 20) : Fp5Model :=
  if h8 : c.val < 8 then Δs.bIn ⟨c.val, h8⟩
  else if c.val < 16 then 0
  else if c.val = 16 then Δs.sGPrev 1
  else if c.val = 17 then Δs.sBInitPrev 1
  else 0

/-- `muA` coefficient of column `c : Fin 20` in `shiftColDiscrepancy`. -/
def coeffMuA (Δs : ShiftIn Fp5Model) (c : Fin 20) : Fp5Model :=
  if h8 : c.val < 8 then Δs.aIn ⟨c.val, h8⟩
  else if c.val < 16 then 0
  else if c.val = 16 then Δs.sGPrev 0
  else if c.val = 17 then Δs.sBInitPrev 0
  else 0

def BadShiftMuD (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 muA muB muC muD : Fp5Model) : Prop :=
  ∃ h : (∃ c : Fin 20, coeffMuD Δs c ≠ 0),
    shiftColDiscrepancy Δw Δs z0 z1 muA muB muC muD (firstFailCol _ h) = 0

def BadShiftMuC (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 muA muB muC : Fp5Model) : Prop :=
  (∀ c : Fin 20, coeffMuD Δs c = 0) ∧
  ∃ h : (∃ c : Fin 20, coeffMuC Δs c ≠ 0),
    shiftColDiscrepancy Δw Δs z0 z1 muA muB muC 0 (firstFailCol _ h) = 0

def BadShiftMuB (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 muA muB : Fp5Model) : Prop :=
  (∀ c : Fin 20, coeffMuD Δs c = 0 ∧ coeffMuC Δs c = 0) ∧
  ∃ h : (∃ c : Fin 20, coeffMuB Δs c ≠ 0),
    shiftColDiscrepancy Δw Δs z0 z1 muA muB 0 0 (firstFailCol _ h) = 0

def BadShiftMuA (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 muA : Fp5Model) : Prop :=
  (∀ c : Fin 20, coeffMuD Δs c = 0 ∧ coeffMuC Δs c = 0 ∧ coeffMuB Δs c = 0) ∧
  ∃ h : (∃ c : Fin 20, coeffMuA Δs c ≠ 0),
    shiftColDiscrepancy Δw Δs z0 z1 muA 0 0 0 (firstFailCol _ h) = 0

def BadShiftZ01 (Δw : MacroRow Fp5Model) (z0 z1 : Fp5Model) : Prop :=
  ∃ h : (∃ c : Fin 20, Δw 0 c ≠ 0 ∨ Δw 1 c ≠ 0 ∨ Δw 2 c ≠ 0 ∨ Δw 3 c ≠ 0),
    let c := firstFailCol _ h
    foldQuadM (Δw 0 c) (Δw 1 c) (Δw 2 c) (Δw 3 c) z0 z1 = 0

/-- Combined reverse-causal `120`-slot peeling bad event (total error `≤ 26 / p^5`). -/
def BadShiftPeel (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 muA muB muC muD gammaSh : Fp5Model) : Prop :=
  BadShiftGamma Δw Δs z0 z1 muA muB muC muD gammaSh ∨
  BadShiftMuD Δw Δs z0 z1 muA muB muC muD ∨
  BadShiftMuC Δw Δs z0 z1 muA muB muC ∨
  BadShiftMuB Δw Δs z0 z1 muA muB ∨
  BadShiftMuA Δw Δs z0 z1 muA ∨
  BadShiftZ01 Δw z0 z1

/-- Exact `FractionLE` bounds for EVERY component of `BadShiftPeel` (`20 + 1 + 1 + 1 + 1 + 2 = 26 / p^5`). -/
theorem badShiftGamma_fractionLE (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 muA muB muC muD : Fp5Model) :
    FractionLE (fun gammaSh => BadShiftGamma Δw Δs z0 z1 muA muB muC muD gammaSh)
      ((20 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases hex : ∃ c : Fin 20, shiftColDiscrepancy Δw Δs z0 z1 muA muB muC muD c ≠ 0
  · obtain ⟨c, hc⟩ := hex
    have hmem : ∃ r ∈ (List.finRange 20).map
        (shiftColDiscrepancy Δw Δs z0 z1 muA muB muC muD), r ≠ 0 :=
      ⟨_, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩, hc⟩
    have hsz := foldResiduals_schwartz_zippel hmem
    have hlen : ((List.finRange 20).map
        (shiftColDiscrepancy Δw Δs z0 z1 muA muB muC muD)).length = 20 := by simp
    rw [hlen] at hsz
    exact hsz.mono_left fun _ h => h.2
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun _ h => hex h.1

theorem badShiftMuD_fractionLE (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 muA muB muC : Fp5Model) :
    FractionLE (fun muD => BadShiftMuD Δw Δs z0 z1 muA muB muC muD)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases hex : ∃ c : Fin 20, coeffMuD Δs c ≠ 0
  · let c := firstFailCol (fun c => coeffMuD Δs c ≠ 0) hex
    have hne : coeffMuD Δs c ≠ 0 := firstFailCol_spec hex
    have hlin : ∀ muD, shiftColDiscrepancy Δw Δs z0 z1 muA muB muC muD c =
        shiftColDiscrepancy Δw Δs z0 z1 muA muB muC 0 c + muD * coeffMuD Δs c := fun muD => by
      unfold shiftColDiscrepancy coeffMuD
      split_ifs <;> ring
    refine (linear_sep_schwartz_zippel (a := shiftColDiscrepancy Δw Δs z0 z1 muA muB muC 0 c) hne).mono_left ?_
    rintro muD ⟨_, h0⟩
    rwa [← hlin muD]
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun _ ⟨h, _⟩ => hex h

theorem badShiftMuC_fractionLE (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 muA muB : Fp5Model) :
    FractionLE (fun muC => BadShiftMuC Δw Δs z0 z1 muA muB muC)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases hex : ∃ c : Fin 20, coeffMuC Δs c ≠ 0
  · let c := firstFailCol (fun c => coeffMuC Δs c ≠ 0) hex
    have hne : coeffMuC Δs c ≠ 0 := firstFailCol_spec hex
    have hlin : ∀ muC, shiftColDiscrepancy Δw Δs z0 z1 muA muB muC 0 c =
        shiftColDiscrepancy Δw Δs z0 z1 muA muB 0 0 c + muC * coeffMuC Δs c := fun muC => by
      unfold shiftColDiscrepancy coeffMuC
      split_ifs <;> ring
    refine (linear_sep_schwartz_zippel (a := shiftColDiscrepancy Δw Δs z0 z1 muA muB 0 0 c) hne).mono_left ?_
    rintro muC ⟨_, _, h0⟩
    rwa [← hlin muC]
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun _ ⟨_, h, _⟩ => hex h

theorem badShiftMuB_fractionLE (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 muA : Fp5Model) :
    FractionLE (fun muB => BadShiftMuB Δw Δs z0 z1 muA muB)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases hex : ∃ c : Fin 20, coeffMuB Δs c ≠ 0
  · let c := firstFailCol (fun c => coeffMuB Δs c ≠ 0) hex
    have hne : coeffMuB Δs c ≠ 0 := firstFailCol_spec hex
    have hlin : ∀ muB, shiftColDiscrepancy Δw Δs z0 z1 muA muB 0 0 c =
        shiftColDiscrepancy Δw Δs z0 z1 muA 0 0 0 c + muB * coeffMuB Δs c := fun muB => by
      unfold shiftColDiscrepancy coeffMuB
      split_ifs <;> ring
    refine (linear_sep_schwartz_zippel (a := shiftColDiscrepancy Δw Δs z0 z1 muA 0 0 0 c) hne).mono_left ?_
    rintro muB ⟨_, _, h0⟩
    rwa [← hlin muB]
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun _ ⟨_, h, _⟩ => hex h

theorem badShiftMuA_fractionLE (Δw : MacroRow Fp5Model) (Δs : ShiftIn Fp5Model)
    (z0 z1 : Fp5Model) :
    FractionLE (fun muA => BadShiftMuA Δw Δs z0 z1 muA)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases hex : ∃ c : Fin 20, coeffMuA Δs c ≠ 0
  · let c := firstFailCol (fun c => coeffMuA Δs c ≠ 0) hex
    have hne : coeffMuA Δs c ≠ 0 := firstFailCol_spec hex
    have hlin : ∀ muA, shiftColDiscrepancy Δw Δs z0 z1 muA 0 0 0 c =
        shiftColDiscrepancy Δw Δs z0 z1 0 0 0 0 c + muA * coeffMuA Δs c := fun muA => by
      unfold shiftColDiscrepancy coeffMuA
      split_ifs <;> ring
    refine (linear_sep_schwartz_zippel (a := shiftColDiscrepancy Δw Δs z0 z1 0 0 0 0 c) hne).mono_left ?_
    rintro muA ⟨_, _, h0⟩
    rwa [← hlin muA]
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun _ ⟨_, h, _⟩ => hex h

theorem badShiftZ01_fractionLE (Δw : MacroRow Fp5Model) :
    FractionLE (fun z : Fin 2 → Fp5Model => BadShiftZ01 Δw (z 0) (z 1))
      ((2 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  by_cases hex : ∃ c : Fin 20, Δw 0 c ≠ 0 ∨ Δw 1 c ≠ 0 ∨ Δw 2 c ≠ 0 ∨ Δw 3 c ≠ 0
  · let c := firstFailCol _ hex
    have hne := firstFailCol_spec hex
    refine (foldQuad_schwartz_zippel hne).mono_left ?_
    rintro z ⟨_, h0⟩
    exact h0
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun _ ⟨h, _⟩ => hex h

/-- **Deterministic `120`-Slot Peel Extraction (`shiftBatch_peel_extract`):**
If `shiftBatchInitialClaimM w₁ s₁ = shiftBatchInitialClaimM w₂ s₂` AND `¬ BadShiftPeel`,
then **EVERY ONE of the `80` `w` slots AND EVERY ONE of the `40` `s` slots are EQUAL**! -/
theorem shiftBatch_peel_extract
    {w₁ w₂ : MacroRow Fp5Model} {s₁ s₂ : ShiftIn Fp5Model}
    {z0 z1 muA muB muC muD gammaSh : Fp5Model}
    (heq : shiftBatchInitialClaimM w₁ s₁ z0 z1 muA muB muC muD gammaSh =
           shiftBatchInitialClaimM w₂ s₂ z0 z1 muA muB muC muD gammaSh)
    (hgood : ¬ BadShiftPeel (macroRowSub w₁ w₂) (shiftInSub s₁ s₂) z0 z1 muA muB muC muD gammaSh) :
    w₁ = w₂ ∧ s₁ = s₂ := by
  set Δw := macroRowSub w₁ w₂
  set Δs := shiftInSub s₁ s₂
  have hnotG : ¬ BadShiftGamma Δw Δs z0 z1 muA muB muC muD gammaSh := fun h => hgood (Or.inl h)
  have hnotD : ¬ BadShiftMuD Δw Δs z0 z1 muA muB muC muD := fun h => hgood (Or.inr (Or.inl h))
  have hnotC : ¬ BadShiftMuC Δw Δs z0 z1 muA muB muC := fun h => hgood (Or.inr (Or.inr (Or.inl h)))
  have hnotB : ¬ BadShiftMuB Δw Δs z0 z1 muA muB := fun h => hgood (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hnotA : ¬ BadShiftMuA Δw Δs z0 z1 muA := fun h => hgood (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hnotZ : ¬ BadShiftZ01 Δw z0 z1 := fun h => hgood (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  -- Step 1: `gammaSh` gives `∀ c, D_c = 0`
  have hpoly0 : (residualsPoly ((List.finRange 20).map
      (shiftColDiscrepancy Δw Δs z0 z1 muA muB muC muD))).eval gammaSh = 0 := by
    rw [← shiftBatchInitialClaimM_sub_eq_residualsPoly, heq, sub_self]
  have hDc : ∀ c : Fin 20, shiftColDiscrepancy Δw Δs z0 z1 muA muB muC muD c = 0 := by
    intro c; by_contra hne; exact hnotG ⟨⟨c, hne⟩, hpoly0⟩
  -- Step 2: `muD` gives `∀ c, coeffMuD Δs c = 0`
  have hD0 : ∀ c : Fin 20, coeffMuD Δs c = 0 := by
    intro c; by_contra hne
    exact hnotD ⟨⟨c, hne⟩, hDc _⟩
  have hDc3 : ∀ c : Fin 20, shiftColDiscrepancy Δw Δs z0 z1 muA muB muC 0 c = 0 := fun c => by
    have h0 := hDc c
    have hlin : shiftColDiscrepancy Δw Δs z0 z1 muA muB muC muD c =
        shiftColDiscrepancy Δw Δs z0 z1 muA muB muC 0 c + muD * coeffMuD Δs c := by
      unfold shiftColDiscrepancy coeffMuD; split_ifs <;> ring
    rw [hlin, hD0 c, mul_zero, add_zero] at h0; exact h0
  -- Step 3: `muC` gives `∀ c, coeffMuC Δs c = 0`
  have hC0 : ∀ c : Fin 20, coeffMuC Δs c = 0 := by
    intro c; by_contra hne
    exact hnotC ⟨hD0, ⟨c, hne⟩, hDc3 _⟩
  have hDc2 : ∀ c : Fin 20, shiftColDiscrepancy Δw Δs z0 z1 muA muB 0 0 c = 0 := fun c => by
    have h0 := hDc3 c
    have hlin : shiftColDiscrepancy Δw Δs z0 z1 muA muB muC 0 c =
        shiftColDiscrepancy Δw Δs z0 z1 muA muB 0 0 c + muC * coeffMuC Δs c := by
      unfold shiftColDiscrepancy coeffMuC; split_ifs <;> ring
    rw [hlin, hC0 c, mul_zero, add_zero] at h0; exact h0
  -- Step 4: `muB` gives `∀ c, coeffMuB Δs c = 0`
  have hB0 : ∀ c : Fin 20, coeffMuB Δs c = 0 := by
    intro c; by_contra hne
    exact hnotB ⟨fun k => ⟨hD0 k, hC0 k⟩, ⟨c, hne⟩, hDc2 _⟩
  have hDc1 : ∀ c : Fin 20, shiftColDiscrepancy Δw Δs z0 z1 muA 0 0 0 c = 0 := fun c => by
    have h0 := hDc2 c
    have hlin : shiftColDiscrepancy Δw Δs z0 z1 muA muB 0 0 c =
        shiftColDiscrepancy Δw Δs z0 z1 muA 0 0 0 c + muB * coeffMuB Δs c := by
      unfold shiftColDiscrepancy coeffMuB; split_ifs <;> ring
    rw [hlin, hB0 c, mul_zero, add_zero] at h0; exact h0
  -- Step 5: `muA` gives `∀ c, coeffMuA Δs c = 0`
  have hA0 : ∀ c : Fin 20, coeffMuA Δs c = 0 := by
    intro c; by_contra hne
    exact hnotA ⟨fun k => ⟨hD0 k, hC0 k, hB0 k⟩, ⟨c, hne⟩, hDc1 _⟩
  have hfq0 : ∀ c : Fin 20, foldQuadM (Δw 0 c) (Δw 1 c) (Δw 2 c) (Δw 3 c) z0 z1 = 0 := fun c => by
    have h0 := hDc1 c
    have hlin : shiftColDiscrepancy Δw Δs z0 z1 muA 0 0 0 c =
        foldQuadM (Δw 0 c) (Δw 1 c) (Δw 2 c) (Δw 3 c) z0 z1 + muA * coeffMuA Δs c := by
      unfold shiftColDiscrepancy coeffMuA; split_ifs <;> ring
    rw [hlin, hA0 c, mul_zero, add_zero] at h0; exact h0
  -- Step 6: `(z0, z1)` gives `∀ b c, Δw b c = 0`
  have hW0 : ∀ (b : Fin 4) (c : Fin 20), Δw b c = 0 := fun b c => by
    by_contra hne
    have h4 : Δw 0 c ≠ 0 ∨ Δw 1 c ≠ 0 ∨ Δw 2 c ≠ 0 ∨ Δw 3 c ≠ 0 := by
      fin_cases b
      · exact Or.inl hne
      · exact Or.inr (Or.inl hne)
      · exact Or.inr (Or.inr (Or.inl hne))
      · exact Or.inr (Or.inr (Or.inr hne))
    exact hnotZ ⟨⟨c, h4⟩, hfq0 _⟩
  constructor
  · funext b c
    exact sub_eq_zero.mp (hW0 b c)
  · cases s₁; cases s₂
    congr 1
    · funext j; exact sub_eq_zero.mp (by simpa [Δs, shiftInSub, coeffMuA, j.isLt] using hA0 ⟨j.val, by omega⟩)
    · funext j; exact sub_eq_zero.mp (by
        have h := hC0 ⟨8 + j.val, by omega⟩
        have h1 : ¬ (8 + j.val < 8) := by omega
        have h2 : 8 + j.val < 16 := by omega
        simpa [Δs, shiftInSub, coeffMuC, h1, h2] using h)
    · funext j; exact sub_eq_zero.mp (by simpa [Δs, shiftInSub, coeffMuB, j.isLt] using hB0 ⟨j.val, by omega⟩)
    · funext j; exact sub_eq_zero.mp (by
        have h := hD0 ⟨8 + j.val, by omega⟩
        have h1 : ¬ (8 + j.val < 8) := by omega
        have h2 : 8 + j.val < 16 := by omega
        simpa [Δs, shiftInSub, coeffMuD, h1, h2] using h)
    · funext r; fin_cases r
      · exact sub_eq_zero.mp (by simpa [Δs, shiftInSub, coeffMuA] using hA0 16)
      · exact sub_eq_zero.mp (by simpa [Δs, shiftInSub, coeffMuB] using hB0 16)
      · exact sub_eq_zero.mp (by simpa [Δs, shiftInSub, coeffMuC] using hC0 16)
      · exact sub_eq_zero.mp (by simpa [Δs, shiftInSub, coeffMuD] using hD0 16)
    · funext r; fin_cases r
      · exact sub_eq_zero.mp (by simpa [Δs, shiftInSub, coeffMuA] using hA0 17)
      · exact sub_eq_zero.mp (by simpa [Δs, shiftInSub, coeffMuB] using hB0 17)
      · exact sub_eq_zero.mp (by simpa [Δs, shiftInSub, coeffMuC] using hC0 17)
      · exact sub_eq_zero.mp (by simpa [Δs, shiftInSub, coeffMuD] using hD0 17)

/-! ## 5. Complete Transparent & ZK Shift-Batching Extraction Theorems -/

/-- **Explicit Transparent Shift-Batching Bad Event (`BadShiftBatchTrans`):**
Either the `m`-round degree-2 shift-batching sumcheck suffers a round flip (`≤ 2*m / p^5`), OR
the reverse-causal `120`-slot challenge peeling hits a Schwartz-Zippel root (`≤ 26 / p^5`).
Total error: `≤ (2 * m + 26) / p^5`. -/
def BadShiftBatchTrans {m : ℕ} (hm : 5 ≤ m) (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (wCur : MacroRow Fp5Model) (wShift : ShiftIn Fp5Model)
    (zHi : Fin (m - 2) → Fp5Model) (z0 z1 muA muB muC muD gammaSh : Fp5Model)
    (trSh : Transcript Fp5Model[X] (fun _ => Fp5Model) m) : Prop :=
  SumcheckHasFlip 2
    (partialHypercubeSum (shiftBatchIntegrand hm W z0 z1 muA muB muC muD gammaSh zHi))
    (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh) trSh ∨
  BadShiftPeel (macroRowSub wCur (mleMacroRow W zHi))
    (shiftInSub wShift (mleShiftIn W zHi)) z0 z1 muA muB muC muD gammaSh

/-- **Transparent Shift-Batching Soundness (`shiftBatch_extract_transparent`):**
Whenever the `m`-round degree-2 shift-batching sumcheck accepts against WHIR column targets
matching `W`, and `¬ BadShiftBatchTrans`, the claimed `120` evaluations `(wCur, wShift)` equal
**EXACTLY** `(mleMacroRow W zHi, mleShiftIn W zHi)`! -/
theorem shiftBatch_extract_transparent {m : ℕ} (hm : 5 ≤ m)
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {wCur : MacroRow Fp5Model} {wShift : ShiftIn Fp5Model}
    {zHi : Fin (m - 2) → Fp5Model} {zWhir : Fin m → Fp5Model}
    {targets : Fin 20 → Fp5Model}
    {z0 z1 muA muB muC muD gammaSh : Fp5Model}
    {trSh : Transcript Fp5Model[X] (fun _ => Fp5Model) m}
    (htargets : ∀ c : Fin 20, Multilinear.mleEval (colTableOfTrace (by omega) W c) zWhir = targets c)
    (hchk : scChecks 2 (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh) trSh)
    (hchals : scChals trSh = List.ofFn zWhir)
    (hclm : scClaim (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh) trSh =
      let (wA, wB, wS, wC) := shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi zWhir
      shiftBatchTargetM wA wB wS wC gammaSh targets)
    (hgood : ¬ BadShiftBatchTrans hm W wCur wShift zHi z0 z1 muA muB muC muD gammaSh trSh) :
    wCur = mleMacroRow W zHi ∧ wShift = mleShiftIn W zHi := by
  have hnoFlip : ¬ SumcheckHasFlip 2
      (partialHypercubeSum (shiftBatchIntegrand hm W z0 z1 muA muB muC muD gammaSh zHi))
      (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh) trSh :=
    fun h => hgood (Or.inl h)
  have hnoPeel : ¬ BadShiftPeel (macroRowSub wCur (mleMacroRow W zHi))
      (shiftInSub wShift (mleShiftIn W zHi)) z0 z1 muA muB muC muD gammaSh :=
    fun h => hgood (Or.inr h)
  have hend : scClaim (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh) trSh =
      partialHypercubeSum (shiftBatchIntegrand hm W z0 z1 muA muB muC muD gammaSh zHi)
        (scChals trSh) := by
    rw [hchals, partialHypercubeSum_full, hclm]
    unfold shiftBatchIntegrand
    simp only [htargets]
  have hinit := sumcheck_no_flip_implies_initial_eq trSh hchk hend hnoFlip
  rw [partialHypercubeSum_nil, shiftBatch_hypercubeSum_eq] at hinit
  exact shiftBatch_peel_extract hinit hnoPeel

/-- Per-round `RbrSound` bound (`≤ 2 / p^5` per round) for the transparent shift-batching sumcheck. -/
theorem shiftBatch_trans_rbr_bound {m : ℕ} (hm : 5 ≤ m)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (wCur : MacroRow Fp5Model) (wShift : ShiftIn Fp5Model)
    (zHi : Fin (m - 2) → Fp5Model) (z0 z1 muA muB muC muD gammaSh : Fp5Model) :
    RbrSound m
      (sumcheckDoomed 2 (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh)
        (partialHypercubeSum (shiftBatchIntegrand hm W z0 z1 muA muB muC muD gammaSh zHi)))
      (fun _ => (2 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  obtain ⟨honest, hspec⟩ := sumcheckSpec_of_coordDeg
    (shiftBatchIntegrand_hasCoordDeg_two hm W z0 z1 muA muB muC muD gammaSh zHi)
  exact hop4_shift_batch_rbr_sound hspec _

/-! ### ZK Shift-Batching Extension (`m + 1` Variables + `ExtraMaskOpening` Discrepancies) -/

/-- Restrict an MSB-extended `(m+1)`-variable trace `WExt : Fin (2^(m-1)) → MacroRow Goldilocks`
to its `b_m = 1` upper half `W_hi : Fin (2^(m-2)) → MacroRow Goldilocks`. -/
def upperHalfTrace {m : ℕ} (hm : 2 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks) :
    Fin (2 ^ (m - 2)) → MacroRow Goldilocks :=
  fun g => WExt ⟨g.val + 2 ^ (m - 2), by
    have hpow : 2 ^ (m - 1) = 2 ^ (m - 2) + 2 ^ (m - 2) := by
      have : m - 1 = (m - 2) + 1 := by omega
      rw [this, pow_succ]; omega
    omega⟩

/-- MSB-blinded multilinear macro-row evaluation at `(zHi, zM)`:
`(1 - zM) * mleMacroRow (lowerHalfTrace WExt) zHi + zM * mleMacroRow (upperHalfTrace WExt) zHi`. -/
def mleMacroRowZk {m : ℕ} (hm : 2 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks)
    (zHi : Fin (m - 2) → Fp5Model) (zM : Fp5Model) : MacroRow Fp5Model :=
  fun b c =>
    (1 - zM) * mleMacroRow (lowerHalfTrace hm WExt) zHi b c +
    zM * mleMacroRow (upperHalfTrace hm WExt) zHi b c

/-- MSB-blinded multilinear `ShiftIn` evaluation at `(zHi, zM)`. -/
def mleShiftInZk {m : ℕ} (hm : 2 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks)
    (zHi : Fin (m - 2) → Fp5Model) (zM : Fp5Model) : ShiftIn Fp5Model where
  aIn j := (1 - zM) * (mleShiftIn (lowerHalfTrace hm WExt) zHi).aIn j +
           zM * (mleShiftIn (upperHalfTrace hm WExt) zHi).aIn j
  cIn j := (1 - zM) * (mleShiftIn (lowerHalfTrace hm WExt) zHi).cIn j +
           zM * (mleShiftIn (upperHalfTrace hm WExt) zHi).cIn j
  bIn j := (1 - zM) * (mleShiftIn (lowerHalfTrace hm WExt) zHi).bIn j +
           zM * (mleShiftIn (upperHalfTrace hm WExt) zHi).bIn j
  dIn j := (1 - zM) * (mleShiftIn (lowerHalfTrace hm WExt) zHi).dIn j +
           zM * (mleShiftIn (upperHalfTrace hm WExt) zHi).dIn j
  sGPrev r := (1 - zM) * (mleShiftIn (lowerHalfTrace hm WExt) zHi).sGPrev r +
              zM * (mleShiftIn (upperHalfTrace hm WExt) zHi).sGPrev r
  sBInitPrev r := (1 - zM) * (mleShiftIn (lowerHalfTrace hm WExt) zHi).sBInitPrev r +
                  zM * (mleShiftIn (upperHalfTrace hm WExt) zHi).sBInitPrev r

/-- `Fp5Model` evaluation of a degree-`deg` ZOOK sum-of-univariates mask polynomial at `x : Fin n → Fp5Model`. -/
def zookMaskEvalFin (g : Nat → Fp5Model) (polyOff deg : Nat) {n : ℕ}
    (x : Fin n → Fp5Model) : Fp5Model :=
  g polyOff + ∑ j : Fin n, ∑ e : Fin deg, g (polyOff + 1 + deg * j.val + e.val) * (x j) ^ (e.val + 1)

theorem zookMaskEvalFin_eq_zookMaskEval (g : Nat → Fp5Model) (polyOff deg : Nat) {n : ℕ}
    (pt : Array GoldilocksExt5) (hsz : pt.size = n) :
    zookMaskEvalFin g polyOff deg (Qrom.arrayToFinExt5 n pt) =
      zookMaskEval g polyOff deg pt := by
  unfold zookMaskEvalFin zookMaskEval
  congr 1
  rw [← Equiv.sum_comp (finCongr hsz.symm)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
  unfold Qrom.arrayToFinExt5
  simp [getElem!_pos pt j.val (by omega)]

theorem zookMaskEvalFin_hasCoordDeg (g : Nat → Fp5Model) (polyOff deg : Nat) {n : ℕ} :
    HasCoordDeg deg (zookMaskEvalFin g polyOff deg (n := n)) := by
  unfold zookMaskEvalFin
  have hterm : ∀ (j : Fin n) (e : Fin deg),
      HasCoordDeg deg (fun x : Fin n → Fp5Model =>
        g (polyOff + 1 + deg * j.val + e.val) * (x j) ^ (e.val + 1)) := fun j e => by
    have hpow : ∀ k : ℕ, HasCoordDeg k (fun x : Fin n → Fp5Model => (x j) ^ k) := fun k => by
      induction k with
      | zero => simpa using hasCoordDeg_const (n := n) (1 : Fp5Model)
      | succ k ih =>
        simpa [pow_succ] using hasCoordDeg_mul ih (hasCoordDeg_coord j)
    have h1 := hasCoordDeg_mul (hasCoordDeg_const (g (polyOff + 1 + deg * j.val + e.val)))
      (hpow (e.val + 1))
    exact hasCoordDeg_mono (by have := e.isLt; omega) h1
  have hsum := hasCoordDeg_sum Finset.univ
    (fun j : Fin n => fun x : Fin n → Fp5Model =>
      ∑ e : Fin deg, g (polyOff + 1 + deg * j.val + e.val) * (x j) ^ (e.val + 1))
    (fun j _ => hasCoordDeg_sum Finset.univ _ fun e _ => hterm j e)
  simpa using hasCoordDeg_add (hasCoordDeg_const (g polyOff)) hsum

theorem zookMaskEvalFin_hypercubeSum (g : Nat → Fp5Model) (polyOff deg n : Nat) :
    (∑ b : Fin n → Bool, zookMaskEvalFin g polyOff deg (fun i => bitF (b i))) =
      zookMaskHypercubeSum g polyOff n deg := by
  rw [zookMaskHypercubeSum_eq_bool_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let arr : Array GoldilocksExt5 := Array.ofFn fun j : Fin n =>
    if b j then GoldilocksExt5.one else GoldilocksExt5.zero
  have hsz : arr.size = n := by simp [arr]
  rw [← zookMaskEvalFin_eq_zookMaskEval g polyOff deg arr hsz]
  congr 1; funext i
  unfold Qrom.arrayToFinExt5
  rw [getElem!_pos arr i.val (by omega)]
  simp only [arr, Array.getElem_ofFn]
  cases b i <;> simp [bitF, ext5_toModel_zero, ext5_toModel_one]

/-- **ZK Degree-2 Shift-Batching Integrand (`shiftBatchIntegrandZk`)** over `xExt : Fin (m + 1) → Fp5Model`:
`eqBit(zM, x_m) * shiftBatchTargetM(wA..wC(x_lo), mleEval(WExt_c, xExt)) + zookMaskEvalFin g shPolyOff 2 xExt`. -/
def shiftBatchIntegrandZk {m : ℕ} (hm : 5 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks) (g : Nat → Fp5Model) (shPolyOff : Nat)
    (zM z0 z1 muA muB muC muD gammaSh : Fp5Model) (zHi : Fin (m - 2) → Fp5Model)
    (xExt : Fin (m + 1) → Fp5Model) : Fp5Model :=
  let xLo : Fin m → Fp5Model := fun i => xExt i.castSucc
  let xm := xExt (Fin.last m)
  let w := shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi xLo
  let raw := shiftBatchTargetM w.1 w.2.1 w.2.2.1 w.2.2.2 gammaSh
    (fun c : Fin 20 => Multilinear.mleEval (colTableOfTrace (m := m + 1) (by omega) WExt c) xExt)
  eqBitM zM xm * raw + zookMaskEvalFin g shPolyOff 2 xExt

/-- `shiftBatchIntegrandZk` has individual variable degree `≤ 2` across ALL `m + 1` variables
(including the MSB blinding coordinate `x_m`!). -/
theorem shiftBatchIntegrandZk_hasCoordDeg_two {m : ℕ} (hm : 5 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks) (g : Nat → Fp5Model) (shPolyOff : Nat)
    (zM z0 z1 muA muB muC muD gammaSh : Fp5Model) (zHi : Fin (m - 2) → Fp5Model) :
    HasCoordDeg 2 (shiftBatchIntegrandZk hm WExt g shPolyOff zM z0 z1 muA muB muC muD gammaSh zHi) := by
  have hmask := zookMaskEvalFin_hasCoordDeg g shPolyOff 2 (n := m + 1)
  have ⟨hwA, hwB, hwS, hwC⟩ := shiftBatchWeightsM_hasCoordDeg_one hm z0 z1 muA muB muC muD zHi
  have hcol : ∀ c : Fin 20,
      HasCoordDeg 1 (fun xExt : Fin (m + 1) → Fp5Model =>
        Multilinear.mleEval (colTableOfTrace (m := m + 1) (by omega) WExt c) xExt) :=
    fun c => hasCoordDeg_of_isMultilinear (mleEval_isMultilinear _)
  -- Prove coordinate degree `≤ 2` directly per coordinate `k : Fin (m + 1)`
  have hmain : HasCoordDeg 2 (fun xExt : Fin (m + 1) → Fp5Model =>
      let xLo : Fin m → Fp5Model := fun i => xExt i.castSucc
      let xm := xExt (Fin.last m)
      let (wA, wB, wS, wC) := shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi xLo
      eqBitM zM xm * shiftBatchTargetM wA wB wS wC gammaSh
        (fun c : Fin 20 => Multilinear.mleEval (colTableOfTrace (m := m + 1) (by omega) WExt c) xExt)) := by
    intro xExt k
    by_cases hk : k = Fin.last m
    · -- At `k = Fin.last m`, `xLo` is CONSTANT, so `wA..wC` are CONSTANTS; `eqBitM zM t` is deg 1,
      -- and each column `mleEval` is deg 1 → product has deg `≤ 2`!
      subst hk
      have hxLo : ∀ t, (fun i : Fin m => Function.update xExt (Fin.last m) t i.castSucc) =
          (fun i : Fin m => xExt i.castSucc) := fun t => funext fun i =>
        Function.update_of_ne (Fin.castSucc_ne_last i) t xExt
      have heq1 : HasCoordDeg 1 (fun x : Fin (m + 1) → Fp5Model => eqBitM zM (x (Fin.last m))) := by
        unfold eqBitM
        simpa using hasCoordDeg_add
          (hasCoordDeg_mul (hasCoordDeg_const (1 - zM))
            (hasCoordDeg_sub (hasCoordDeg_const 1) (hasCoordDeg_coord (Fin.last m))))
          (hasCoordDeg_mul (hasCoordDeg_const zM) (hasCoordDeg_coord (Fin.last m)))
      let w0 := shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi (fun i => xExt i.castSucc)
      have hraw1 : HasCoordDeg 1 (fun x : Fin (m + 1) → Fp5Model =>
          shiftBatchTargetM w0.1 w0.2.1 w0.2.2.1 w0.2.2.2 gammaSh
            (fun c => Multilinear.mleEval (colTableOfTrace (m := m + 1) (by omega) WExt c) x)) := by
        have hsc : ∀ (a : Fp5Model) {F : (Fin (m + 1) → Fp5Model) → Fp5Model},
            HasCoordDeg 1 F → HasCoordDeg 1 (fun x => a * F x) := fun a F hF => by
          simpa using hasCoordDeg_mul (hasCoordDeg_const a) hF
        unfold shiftBatchTargetM
        exact hasCoordDeg_add (hasCoordDeg_add (hasCoordDeg_add
          (hsc _ (hasCoordDeg_sum Finset.univ _ fun c _ => hsc _ (hcol _)))
          (hsc _ (hasCoordDeg_sum Finset.univ _ fun c _ => hsc _ (hcol _))))
          (hsc _ (hasCoordDeg_add (hsc _ (hcol 16)) (hsc _ (hcol 17)))))
          (hsc _ (hasCoordDeg_add (hsc _ (hcol 18)) (hsc _ (hcol 19))))
      obtain ⟨p, hp, hpe⟩ := (hasCoordDeg_mul heq1 hraw1) xExt (Fin.last m)
      exact ⟨p, hp, fun t => by dsimp only; rw [hxLo t]; exact hpe t⟩
    · -- At `k ≠ Fin.last m`, `xm` is CONSTANT, so `eqBitM zM xm` is CONSTANT; `wA..wC` have deg 1 in `k`,
      -- and each column `mleEval` has deg 1 in `k` → product has deg `≤ 2`!
      have hxm : ∀ t, Function.update xExt k t (Fin.last m) = xExt (Fin.last m) := fun t =>
        Function.update_of_ne (Ne.symm hk) t xExt
      have liftLo : ∀ {F : (Fin m → Fp5Model) → Fp5Model}, HasCoordDeg 1 F →
          HasCoordDeg 1 (fun x : Fin (m + 1) → Fp5Model => F (fun i => x i.castSucc)) := fun {F} hF x j => by
        by_cases hj : j = Fin.last m
        · subst hj
          have hno : ∀ t, (fun i : Fin m => Function.update x (Fin.last m) t i.castSucc) =
              (fun i => x i.castSucc) := fun t => funext fun i => Function.update_of_ne (Fin.castSucc_ne_last i) t x
          exact ⟨Polynomial.C (F (fun i => x i.castSucc)), by simp, fun t => by dsimp only; rw [Polynomial.eval_C, hno t]⟩
        · let j' : Fin m := ⟨j.val, by have := j.isLt; have : j.val ≠ m := fun h => hj (Fin.ext h); omega⟩
          have hupd : ∀ t, (fun i : Fin m => Function.update x j t i.castSucc) =
              Function.update (fun i : Fin m => x i.castSucc) j' t := fun t => funext fun i => by
            by_cases hi : i = j'
            · subst hi; have : j'.castSucc = j := Fin.ext rfl; simp [this]
            · have : i.castSucc ≠ j := fun h => hi (Fin.ext (by have := congrArg Fin.val h; exact this))
              simp [hi, this]
          obtain ⟨p, hp, hpe⟩ := hF (fun i => x i.castSucc) j'
          exact ⟨p, hp, fun t => by dsimp only; rw [hupd t, hpe t]⟩
      have hsc : ∀ (a : Fp5Model) {d : ℕ} {F : (Fin (m + 1) → Fp5Model) → Fp5Model},
          HasCoordDeg d F → HasCoordDeg d (fun x => a * F x) := fun a _ F hF => by
        simpa using hasCoordDeg_mul (hasCoordDeg_const a) hF
      have hraw2 : HasCoordDeg 2 (fun x : Fin (m + 1) → Fp5Model =>
          let xLo : Fin m → Fp5Model := fun i => x i.castSucc
          let (wA, wB, wS, wC) := shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi xLo
          shiftBatchTargetM wA wB wS wC gammaSh
            (fun c => Multilinear.mleEval (colTableOfTrace (m := m + 1) (by omega) WExt c) x)) := by
        unfold shiftBatchTargetM
        exact hasCoordDeg_add (hasCoordDeg_add (hasCoordDeg_add
          (hasCoordDeg_mul (liftLo hwA) (hasCoordDeg_sum Finset.univ _ fun c _ => hsc _ (hcol _)))
          (hasCoordDeg_mul (liftLo hwB) (hasCoordDeg_sum Finset.univ _ fun c _ => hsc _ (hcol _))))
          (hasCoordDeg_mul (liftLo hwS) (hasCoordDeg_add (hsc _ (hcol 16)) (hsc _ (hcol 17)))))
          (hasCoordDeg_mul (liftLo hwC) (hasCoordDeg_add (hsc _ (hcol 18)) (hsc _ (hcol 19))))
      obtain ⟨p, hp, hpe⟩ := (hsc (eqBitM zM (xExt (Fin.last m))) hraw2) xExt k
      exact ⟨p, hp, fun t => by dsimp only; rw [hxm t, ← hpe t]⟩
  exact hasCoordDeg_add hmain hmask

/-- **Exact ZK Shift-Batching Hypercube Sum Theorem (`shiftBatch_hypercubeSum_zk_eq`):**
Summing `shiftBatchIntegrandZk` over `{0, 1}^{m+1}` equals **EXACTLY**
`shiftBatchInitialClaimM (mleMacroRowZk WExt zHi zM) (mleShiftInZk WExt zHi zM) ... + zookMaskHypercubeSum g shPolyOff (m + 1) 2`! -/
theorem shiftBatch_hypercubeSum_zk_eq {m : ℕ} (hm : 5 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks) (g : Nat → Fp5Model) (shPolyOff : Nat)
    (zM z0 z1 muA muB muC muD gammaSh : Fp5Model) (zHi : Fin (m - 2) → Fp5Model) :
    (∑ xExt : Fin (m + 1) → Bool,
      shiftBatchIntegrandZk hm WExt g shPolyOff zM z0 z1 muA muB muC muD gammaSh zHi
        (fun i => bitF (xExt i))) =
    shiftBatchInitialClaimM (mleMacroRowZk (by omega) WExt zHi zM)
      (mleShiftInZk (by omega) WExt zHi zM) z0 z1 muA muB muC muD gammaSh +
    zookMaskHypercubeSum g shPolyOff (m + 1) 2 := by
  have hsplit : (∑ xExt : Fin (m + 1) → Bool,
      shiftBatchIntegrandZk hm WExt g shPolyOff zM z0 z1 muA muB muC muD gammaSh zHi
        (fun i => bitF (xExt i))) =
      (∑ xExt : Fin (m + 1) → Bool,
        let xLo : Fin m → Fp5Model := fun i => bitF (xExt i.castSucc)
        let w := shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi xLo
        eqBitM zM (bitF (xExt (Fin.last m))) *
          shiftBatchTargetM w.1 w.2.1 w.2.2.1 w.2.2.2 gammaSh
            (fun c : Fin 20 => Multilinear.mleEval (colTableOfTrace (m := m + 1) (by omega) WExt c)
              (fun i => bitF (xExt i)))) +
      (∑ xExt : Fin (m + 1) → Bool,
        zookMaskEvalFin g shPolyOff 2 (fun i => bitF (xExt i))) := by
    rw [← Finset.sum_add_distrib]
    rfl
  rw [hsplit, zookMaskEvalFin_hypercubeSum]
  refine congrArg (· + _) ?_
  -- Split `xExt : Fin (m + 1) → Bool` into `(xm : Bool, xLo : Fin m → Bool)`
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    Fin.snocEquiv (fun _ : Fin (m + 1) => Bool)
  refine (Equiv.sum_comp e _).symm.trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hcolBool : ∀ (xLo : Fin m → Bool) (xm : Bool) (c : Fin 20),
      Multilinear.mleEval (colTableOfTrace (m := m + 1) (by omega) WExt c)
        (fun i => bitF (e (xm, xLo) i)) =
      if xm then
        Multilinear.mleEval (colTableOfTrace (m := m) (by omega) (upperHalfTrace (by omega) WExt) c)
          (fun i => bitF (xLo i))
      else
        Multilinear.mleEval (colTableOfTrace (m := m) (by omega) (lowerHalfTrace (by omega) WExt) c)
          (fun i => bitF (xLo i)) := fun xLo xm c => by
    rw [mleEval_bool]
    have hnat : natOfBits (e (xm, xLo)) = natOfBits xLo + if xm then 2 ^ m else 0 := by
      rw [natOfBits_eq_sum, natOfBits_eq_sum, Fin.sum_univ_castSucc]
      simp only [e, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    have hpow : 2 ^ m = 4 * 2 ^ (m - 2) := by
      have hm2 : m = (m - 2) + 2 := by omega
      calc 2 ^ m = 2 ^ ((m - 2) + 2) := by conv_lhs => rw [hm2]
        _ = 2 ^ (m - 2) * 2 ^ 2 := by rw [pow_add]
        _ = 4 * 2 ^ (m - 2) := by ring
    cases xm
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hnat ⊢
      rw [mleEval_bool]
      unfold colTableOfTrace lowerHalfTrace
      simp only [hnat]
    · simp only [↓reduceIte] at hnat ⊢
      rw [mleEval_bool]
      unfold colTableOfTrace upperHalfTrace
      have hdiv : (natOfBits xLo + 2 ^ m) / 4 = natOfBits xLo / 4 + 2 ^ (m - 2) := by omega
      have hmod : (natOfBits xLo + 2 ^ m) % 4 = natOfBits xLo % 4 := by omega
      simp only [hnat, hdiv, hmod]
  have hhalf : ∀ (xm : Bool),
      (∑ xLo : Fin m → Bool,
        let xLoF : Fin m → Fp5Model := fun i => bitF (e (xm, xLo) i.castSucc)
        let w := shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi xLoF
        eqBitM zM (bitF (e (xm, xLo) (Fin.last m))) *
          shiftBatchTargetM w.1 w.2.1 w.2.2.1 w.2.2.2 gammaSh
            (fun c => Multilinear.mleEval (colTableOfTrace (m := m + 1) (by omega) WExt c)
              (fun i => bitF (e (xm, xLo) i)))) =
      eqBitM zM (bitF xm) *
        shiftBatchInitialClaimM
          (mleMacroRow (if xm then upperHalfTrace (by omega) WExt else lowerHalfTrace (by omega) WExt) zHi)
          (mleShiftIn (if xm then upperHalfTrace (by omega) WExt else lowerHalfTrace (by omega) WExt) zHi)
          z0 z1 muA muB muC muD gammaSh := fun xm => by
    rw [← shiftBatch_hypercubeSum_eq hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xLo _ => ?_
    have hlo : (fun i : Fin m => bitF (F := Fp5Model) (e (xm, xLo) i.castSucc)) = fun i => bitF (xLo i) := by
      funext i; simp [e]
    have hhi : bitF (F := Fp5Model) (e (xm, xLo) (Fin.last m)) = bitF xm := by simp [e]
    have hcolEq :
        (fun c : Fin 20 => Multilinear.mleEval (colTableOfTrace (m := m + 1) (by omega) WExt c)
          (fun i => bitF (e (xm, xLo) i))) =
        (fun c : Fin 20 => Multilinear.mleEval
          (colTableOfTrace (m := m) (by omega) (if xm then upperHalfTrace (by omega) WExt else lowerHalfTrace (by omega) WExt) c)
          (fun i => bitF (xLo i))) := funext fun c => by
      rw [hcolBool xLo xm c]; cases xm <;> rfl
    dsimp only
    rw [hlo, hhi, hcolEq]
    rfl
  refine (congrArg₂ (· + ·) (hhalf true) (hhalf false)).trans ?_
  have hlin : ∀ (wL wH : MacroRow Fp5Model) (sL sH : ShiftIn Fp5Model),
      (1 - zM) * shiftBatchInitialClaimM wL sL z0 z1 muA muB muC muD gammaSh +
      zM * shiftBatchInitialClaimM wH sH z0 z1 muA muB muC muD gammaSh =
      shiftBatchInitialClaimM
        (fun b c => (1 - zM) * wL b c + zM * wH b c)
        { aIn := fun j => (1 - zM) * sL.aIn j + zM * sH.aIn j
          cIn := fun j => (1 - zM) * sL.cIn j + zM * sH.cIn j
          bIn := fun j => (1 - zM) * sL.bIn j + zM * sH.bIn j
          dIn := fun j => (1 - zM) * sL.dIn j + zM * sH.dIn j
          sGPrev := fun r => (1 - zM) * sL.sGPrev r + zM * sH.sGPrev r
          sBInitPrev := fun r => (1 - zM) * sL.sBInitPrev r + zM * sH.sBInitPrev r }
        z0 z1 muA muB muC muD gammaSh := fun wL wH sL sH => by
    unfold shiftBatchInitialClaimM foldQuadM
    dsimp only
    have hS1 : (1 - zM) * (∑ c : Fin 20, gammaSh ^ c.val *
        ((1 - z1) * ((1 - z0) * wL 0 c + z0 * wL 1 c) + z1 * ((1 - z0) * wL 2 c + z0 * wL 3 c))) +
      zM * (∑ c : Fin 20, gammaSh ^ c.val *
        ((1 - z1) * ((1 - z0) * wH 0 c + z0 * wH 1 c) + z1 * ((1 - z0) * wH 2 c + z0 * wH 3 c))) =
      ∑ c : Fin 20, gammaSh ^ c.val *
        ((1 - z1) * ((1 - z0) * ((1 - zM) * wL 0 c + zM * wH 0 c) + z0 * ((1 - zM) * wL 1 c + zM * wH 1 c)) +
         z1 * ((1 - z0) * ((1 - zM) * wL 2 c + zM * wH 2 c) + z0 * ((1 - zM) * wL 3 c + zM * wH 3 c))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hS2 : (1 - zM) * (∑ j : Fin 8, (gammaSh ^ j.val * (muA * sL.aIn j + muB * sL.bIn j) +
        gammaSh ^ (8 + j.val) * (muC * sL.cIn j + muD * sL.dIn j))) +
      zM * (∑ j : Fin 8, (gammaSh ^ j.val * (muA * sH.aIn j + muB * sH.bIn j) +
        gammaSh ^ (8 + j.val) * (muC * sH.cIn j + muD * sH.dIn j))) =
      ∑ j : Fin 8, (gammaSh ^ j.val * (muA * ((1 - zM) * sL.aIn j + zM * sH.aIn j) +
          muB * ((1 - zM) * sL.bIn j + zM * sH.bIn j)) +
        gammaSh ^ (8 + j.val) * (muC * ((1 - zM) * sL.cIn j + zM * sH.cIn j) +
          muD * ((1 - zM) * sL.dIn j + zM * sH.dIn j))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linear_combination hS1 + hS2
  have heqT : eqBitM zM (bitF true) = zM := by unfold eqBitM; simp [bitF]
  have heqF : eqBitM zM (bitF false) = 1 - zM := by unfold eqBitM; simp [bitF]
  rw [heqT, heqF, add_comm]
  exact hlin (mleMacroRow (lowerHalfTrace (by omega) WExt) zHi)
             (mleMacroRow (upperHalfTrace (by omega) WExt) zHi)
             (mleShiftIn (lowerHalfTrace (by omega) WExt) zHi)
             (mleShiftIn (upperHalfTrace (by omega) WExt) zHi)

/-- **Explicit `eta`-Batching Bad Event for `buildHop4ZkMaskBatch` (`BadZkMaskEta`):**
Some discrepancy in `hop4ZkMaskDiscrepancies` (`2 * records.size + 4` equations) is nonzero,
yet the `eta`-folded polynomial evaluates to `0` (`≤ (2 * records.size + 4) / p^5` via
`buildHop4ZkMaskBatch_eta_schwartz_zippel`). -/
def BadZkMaskEta (g : Nat → Fp5Model) (layout : Hop4ZkMaskLayout)
    (pubRat : GoldilocksExt5) (records : Array GkrZkLayerRecord)
    (rLu : Array GoldilocksExt5) (yFinal lamNum lamDen offsetAir : GoldilocksExt5)
    (zAirExt : Array GoldilocksExt5) (maskEvalAir offsetSh : GoldilocksExt5)
    (zShExt : Array GoldilocksExt5) (maskEvalSh eta : GoldilocksExt5) : Prop :=
  let discs := hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
    lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh
  (∃ d ∈ discs, d ≠ 0) ∧ (residualsPoly discs).eval (GoldilocksExt5.toModel eta) = 0

/-- **Explicit ZK Shift-Batching Bad Event (`BadShiftBatchZk`):**
Union of:
1. `BadZkMaskEta` (`≤ (2 * records.size + 4) / p^5`),
2. `SumcheckHasFlip 2` on the `(m + 1)`-round ZK shift-batching sumcheck (`≤ 2*(m+1) / p^5`),
3. `BadShiftPeel` on `(z0, z1, muA..D, gammaSh)` (`≤ 26 / p^5`). -/
def BadShiftBatchZk {m : ℕ} (hm : 5 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks) (g : Nat → Fp5Model)
    (layout : Hop4ZkMaskLayout) (pubRat : GoldilocksExt5)
    (records : Array GkrZkLayerRecord) (rLu : Array GoldilocksExt5)
    (yFinal lamNum lamDen offsetAir : GoldilocksExt5)
    (zAirExt : Array GoldilocksExt5) (maskEvalAir offsetSh : GoldilocksExt5)
    (zShExt : Array GoldilocksExt5) (maskEvalSh eta : GoldilocksExt5)
    (wCur : MacroRow Fp5Model) (wShift : ShiftIn Fp5Model)
    (zHi : Fin (m - 2) → Fp5Model) (zM z0 z1 muA muB muC muD gammaSh : Fp5Model)
    (trSh : Transcript Fp5Model[X] (fun _ => Fp5Model) (m + 1)) : Prop :=
  BadZkMaskEta g layout pubRat records rLu yFinal lamNum lamDen offsetAir
    zAirExt maskEvalAir offsetSh zShExt maskEvalSh eta ∨
  SumcheckHasFlip 2
    (partialHypercubeSum (shiftBatchIntegrandZk hm WExt g layout.shPolyOff zM z0 z1 muA muB muC muD gammaSh zHi))
    (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh + GoldilocksExt5.toModel offsetSh) trSh ∨
  BadShiftPeel (macroRowSub wCur (mleMacroRowZk (by omega) WExt zHi zM))
    (shiftInSub wShift (mleShiftInZk (by omega) WExt zHi zM)) z0 z1 muA muB muC muD gammaSh

/-- **ZK Shift-Batching & `ExtraMaskOpening` Soundness (`shiftBatch_extract_zk`):**
Whenever the ZK `(m + 1)`-round shift-batching sumcheck accepts against `(targetsExt, gMask)`
with `maskInner msbWeights g = maskComb.toModel`, valid slot bounds `hb`, and `¬ BadShiftBatchZk`:
1. **ALL `2 * records.size + 4` ZOOK mask discrepancies vanish (`∀ d ∈ discs, d = 0`)**, AND
2. **`wCur = mleMacroRowZk WExt zHi zM` AND `wShift = mleShiftInZk WExt zHi zM`**! -/
theorem shiftBatch_extract_zk {m : ℕ} (hm : 5 ≤ m)
    {WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks} {g : Nat → Fp5Model}
    {layout : Hop4ZkMaskLayout} {pubRat : GoldilocksExt5}
    {records : Array GkrZkLayerRecord} {rLu : Array GoldilocksExt5}
    {yFinal lamNum lamDen offsetAir : GoldilocksExt5}
    {zAirExt : Array GoldilocksExt5} {maskEvalAir offsetSh : GoldilocksExt5}
    {zShExt : Array GoldilocksExt5} {maskEvalSh eta : GoldilocksExt5}
    {wCur : MacroRow Fp5Model} {wShift : ShiftIn Fp5Model}
    {zHi : Fin (m - 2) → Fp5Model} {zWhir : Fin m → Fp5Model}
    {targetsExt : Fin 20 → Fp5Model}
    {zM zMSh z0 z1 muA muB muC muD gammaSh : Fp5Model}
    {trSh : Transcript Fp5Model[X] (fun _ => Fp5Model) (m + 1)}
    (hlayoutM : layout.m = m)
    (hzShSz : zShExt.size = m + 1)
    (hzShPt : Qrom.arrayToFinExt5 (m + 1) zShExt = Fin.snoc zWhir zMSh)
    (hb : Hop4ZkBatchSlotBounds layout records zAirExt zShExt)
    (hmaskBatch :
      let res := buildHop4ZkMaskBatch layout pubRat records rLu yFinal lamNum lamDen offsetAir
        zAirExt maskEvalAir offsetSh zShExt maskEvalSh eta
      maskInner res.1 g = GoldilocksExt5.toModel res.2)
    (htargets : ∀ c : Fin 20,
      Multilinear.mleEval (colTableOfTrace (m := m + 1) (by omega) WExt c) (Fin.snoc zWhir zMSh) =
        targetsExt c)
    (hchk : scChecks 2 (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh +
      GoldilocksExt5.toModel offsetSh) trSh)
    (hchals : scChals trSh = List.ofFn (Fin.snoc zWhir zMSh))
    (hclm : scClaim (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh +
      GoldilocksExt5.toModel offsetSh) trSh =
      let (wA, wB, wS, wC) := shiftBatchWeightsM hm z0 z1 muA muB muC muD zHi zWhir
      eqBitM zM zMSh * shiftBatchTargetM wA wB wS wC gammaSh targetsExt +
        GoldilocksExt5.toModel maskEvalSh)
    (hgood : ¬ BadShiftBatchZk hm WExt g layout pubRat records rLu yFinal lamNum lamDen offsetAir
      zAirExt maskEvalAir offsetSh zShExt maskEvalSh eta wCur wShift zHi zM z0 z1 muA muB muC muD gammaSh trSh) :
    (∀ d ∈ hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh, d = 0) ∧
    wCur = mleMacroRowZk (by omega) WExt zHi zM ∧
    wShift = mleShiftInZk (by omega) WExt zHi zM := by
  have hnotEta : ¬ BadZkMaskEta g layout pubRat records rLu yFinal lamNum lamDen offsetAir
      zAirExt maskEvalAir offsetSh zShExt maskEvalSh eta := fun h => hgood (Or.inl h)
  have hnoFlip : ¬ SumcheckHasFlip 2
      (partialHypercubeSum (shiftBatchIntegrandZk hm WExt g layout.shPolyOff zM z0 z1 muA muB muC muD gammaSh zHi))
      (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh + GoldilocksExt5.toModel offsetSh) trSh :=
    fun h => hgood (Or.inr (Or.inl h))
  have hnoPeel : ¬ BadShiftPeel (macroRowSub wCur (mleMacroRowZk (by omega) WExt zHi zM))
      (shiftInSub wShift (mleShiftInZk (by omega) WExt zHi zM)) z0 z1 muA muB muC muD gammaSh :=
    fun h => hgood (Or.inr (Or.inr h))
  -- Step 1: Extract ALL `2 * records.size + 4` ZOOK mask equations = 0 via `buildHop4ZkMaskBatch_inner`!
  have hinner := (buildHop4ZkMaskBatch_inner g layout pubRat records rLu yFinal lamNum lamDen
    offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh eta hb).2
  have hpoly0 : (residualsPoly (hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh)).eval
      (GoldilocksExt5.toModel eta) = 0 := by
    rw [← hinner, hmaskBatch, sub_self]
  have hdiscs0 : ∀ d ∈ hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh, d = 0 := by
    intro d hd; by_contra hne; exact hnotEta ⟨⟨d, hd, hne⟩, hpoly0⟩
  -- Pull out `offsetSh` and `maskEvalSh` exact identities!
  have hoffSh : zookMaskHypercubeSum g layout.shPolyOff (m + 1) 2 = GoldilocksExt5.toModel offsetSh := by
    have hmem : zookMaskHypercubeSum g layout.shPolyOff (layout.m + 1) 2 - GoldilocksExt5.toModel offsetSh ∈
        hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal lamNum lamDen offsetAir
          zAirExt maskEvalAir offsetSh zShExt maskEvalSh := by
      unfold hop4ZkMaskDiscrepancies; simp
    have h0 := hdiscs0 _ hmem
    rw [hlayoutM] at h0
    exact sub_eq_zero.mp h0
  have hmevSh : zookMaskEvalFin g layout.shPolyOff 2 (Fin.snoc zWhir zMSh) = GoldilocksExt5.toModel maskEvalSh := by
    have hmem : zookMaskEval g layout.shPolyOff 2 zShExt - GoldilocksExt5.toModel maskEvalSh ∈
        hop4ZkMaskDiscrepancies g layout pubRat records rLu yFinal lamNum lamDen offsetAir
          zAirExt maskEvalAir offsetSh zShExt maskEvalSh := by
      unfold hop4ZkMaskDiscrepancies; simp
    have h0 := sub_eq_zero.mp (hdiscs0 _ hmem)
    rw [← hzShPt, zookMaskEvalFin_eq_zookMaskEval g layout.shPolyOff 2 zShExt hzShSz]
    exact h0
  -- Step 2: Run `(m + 1)`-round degree-2 ZK shift-batching sumcheck extraction!
  have hend : scClaim (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh +
      GoldilocksExt5.toModel offsetSh) trSh =
      partialHypercubeSum (shiftBatchIntegrandZk hm WExt g layout.shPolyOff zM z0 z1 muA muB muC muD gammaSh zHi)
        (scChals trSh) := by
    rw [hchals, partialHypercubeSum_full, hclm]
    unfold shiftBatchIntegrandZk
    have hlo : (fun i : Fin m => (Fin.snoc zWhir zMSh : Fin (m + 1) → Fp5Model) i.castSucc) = zWhir :=
      funext fun i => Fin.snoc_castSucc (α := fun _ => Fp5Model) zMSh zWhir i
    have hlast : (Fin.snoc zWhir zMSh : Fin (m + 1) → Fp5Model) (Fin.last m) = zMSh :=
      Fin.snoc_last (α := fun _ => Fp5Model) zMSh zWhir
    dsimp only
    rw [hlo, hlast, hmevSh]
    simp only [htargets]
  have hinit := sumcheck_no_flip_implies_initial_eq trSh hchk hend hnoFlip
  rw [partialHypercubeSum_nil, shiftBatch_hypercubeSum_zk_eq, hoffSh] at hinit
  have hraw : shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh =
      shiftBatchInitialClaimM (mleMacroRowZk (by omega) WExt zHi zM)
        (mleShiftInZk (by omega) WExt zHi zM) z0 z1 muA muB muC muD gammaSh :=
    add_right_cancel hinit
  obtain ⟨hwEq, hsEq⟩ := shiftBatch_peel_extract hraw hnoPeel
  exact ⟨hdiscs0, hwEq, hsEq⟩

/-- Per-round `RbrSound` bound (`≤ 2 / p^5` per round) for the ZK `(m + 1)`-round shift-batching sumcheck. -/
theorem shiftBatch_zk_rbr_bound {m : ℕ} (hm : 5 ≤ m)
    (WExt : Fin (2 ^ (m - 1)) → MacroRow Goldilocks) (g : Nat → Fp5Model) (shPolyOff : Nat)
    (wCur : MacroRow Fp5Model) (wShift : ShiftIn Fp5Model)
    (zHi : Fin (m - 2) → Fp5Model) (zM z0 z1 muA muB muC muD gammaSh offsetSh : Fp5Model) :
    RbrSound (m + 1)
      (sumcheckDoomed 2 (shiftBatchInitialClaimM wCur wShift z0 z1 muA muB muC muD gammaSh + offsetSh)
        (partialHypercubeSum (shiftBatchIntegrandZk hm WExt g shPolyOff zM z0 z1 muA muB muC muD gammaSh zHi)))
      (fun _ => (2 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  obtain ⟨honest, hspec⟩ := sumcheckSpec_of_coordDeg
    (shiftBatchIntegrandZk_hasCoordDeg_two hm WExt g shPolyOff zM z0 z1 muA muB muC muD gammaSh zHi)
  exact hop4_shift_batch_rbr_sound hspec _

/-! ## 6. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.shiftBatch_hypercubeSum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftBatch_hypercubeSum_eq

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.shiftBatch_extract_transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shiftBatch_extract_transparent

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.shiftBatch_extract_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shiftBatch_extract_zk

end Cryptix.CertiWHIR.Exec.TraceExtract
