import Cryptix.CertiWHIR.Hop4Air
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound
import CryptixProofs.CertiWHIR.Exec.TraceExtract.BaseFieldExtract

/-!
# Boundary 1, Stage 1A: Generic Sumcheck Transcript Extraction, `HasCoordDeg`, & Multivariate Schwartz-Zippel

Reusable foundation shared by the Shift-Batching, Outer AIR, and `4`-Ary / Top-Binary GKR
sumcheck extractors (zero `sorry`, zero custom axioms):

1. **Transcript Decomposition & `SumcheckHasFlip`:**
   - `transcriptPrefix`, `transcriptMsgAt`, `transcriptChalAt`, `SumcheckHasFlip`.
   - `sumcheck_no_flip_implies_initial_eq`: if `scChecks deg σ₀ tr`, `scClaim σ₀ tr = trueSum (scChals tr)`,
     and `¬ SumcheckHasFlip deg trueSum σ₀ tr`, then **`σ₀ = trueSum []`** unconditionally.
   - `sumcheck_flip_rbr_bound`: every round `i < n` has `RbrSound` flip probability `≤ deg / p^5`.
2. **Executable `recvSumcheckPolyWith` & Loop Refinement:**
   - `evalPolyHorner_refines`: executable Horner evaluation equals `Polynomial.eval` in `Fp5Model`.
   - `recvSumcheckPolyWith_refines`: every accepting `recvSumcheckPolyWith H deg` step yields a
     concrete `q : Fp5Model[X]` passing `sumcheckRoundAccept deg` and `q.eval α = nextClaim`.
   - `sumcheckLoop_refines`: lifts any `n`-round `for _ in [0:n]` loop calling `recvSumcheckPolyWith`
     to a concrete `Transcript Fp5Model[X] (fun _ => Fp5Model) n`.
3. **Coordinate-Degree `HasCoordDeg` & Automatic `SumcheckSpec` Builder:**
   - `HasCoordDeg d F`: `F : (Fin n → Fp5Model) → Fp5Model` has individual variable degree `≤ d`.
   - Closed under constants, coordinates, multilinear functions, `+`, `-`, `neg`, `*`, and sums.
   - `sumcheckSpec_of_coordDeg`: builds an exact `SumcheckSpec d (partialHypercubeSum F) honest`!
4. **Multivariate Schwartz-Zippel Over `Fp5Model` (`|Fp5Model| = p^5`):**
   - `linear_sep_schwartz_zippel` (`≤ 1 / p^5`),
   - `foldQuad_schwartz_zippel` (`≤ 2 / p^5` on `(z0, z1)`),
   - `mle_schwartz_zippel` (`≤ k / p^5` on `Fin k → Fp5Model` for ANY nonzero multilinear function!).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Transcript Prefix/Step Accessors & `SumcheckHasFlip` -/

/-- Prefix of length `k ≤ n` of a transcript of length `n`. -/
def transcriptPrefix {Msg : Type*} {Chal : ℕ → Type*} :
    {n : ℕ} → Transcript Msg Chal n → (k : ℕ) → k ≤ n → Transcript Msg Chal k
  | 0, .nil, k, hk => (Nat.le_zero.mp hk) ▸ .nil
  | m + 1, .snoc t' h c, k, hk =>
    if heq : k = m + 1 then heq ▸ (t'.snoc h c)
    else transcriptPrefix t' k (by omega)

/-- Prover message at round `i < n` of a transcript of length `n`. -/
def transcriptMsgAt {Msg : Type*} {Chal : ℕ → Type*} :
    {n : ℕ} → Transcript Msg Chal n → (i : Fin n) → Msg
  | 0, _, i => Fin.elim0 i
  | m + 1, .snoc t' h _, i =>
    if hi : i.val = m then h
    else transcriptMsgAt t' ⟨i.val, by omega⟩

/-- Verifier challenge at round `i < n` of a transcript of length `n`. -/
def transcriptChalAt {Msg : Type*} {Chal : ℕ → Type*} :
    {n : ℕ} → Transcript Msg Chal n → (i : Fin n) → Chal i.val
  | 0, _, i => Fin.elim0 i
  | m + 1, .snoc t' _ c, i =>
    if hi : i.val = m then cast (congrArg Chal hi.symm) c
    else transcriptChalAt t' ⟨i.val, by omega⟩

private theorem transcriptPrefix_self {Msg : Type*} {Chal : ℕ → Type*} :
    ∀ {n : ℕ} (t : Transcript Msg Chal n), transcriptPrefix t n le_rfl = t
  | 0, .nil => rfl
  | _ + 1, .snoc _ _ _ => by simp [transcriptPrefix]

private theorem transcriptPrefix_snoc_lt {Msg : Type*} {Chal : ℕ → Type*}
    {m k : ℕ} (t : Transcript Msg Chal m) (h : Msg) (c : Chal m) (hk : k ≤ m) :
    transcriptPrefix (t.snoc h c) k (Nat.le_succ_of_le hk) = transcriptPrefix t k hk := by
  have hne : k ≠ m + 1 := by omega
  simp [transcriptPrefix, hne]

/-- **Explicit Sumcheck Round-Flip Bad Event (`SumcheckHasFlip`):**
Some round `i < n` of the `n`-round degree-`deg` sumcheck transcript flips the state function
`sumcheckDoomed deg σ₀ trueSum` from doomed at round `i` to not-doomed at round `i + 1`. -/
def SumcheckHasFlip (deg : ℕ) {n : ℕ} (trueSum : List Fp5Model → Fp5Model) (σ₀ : Fp5Model)
    (tr : Transcript Fp5Model[X] (fun _ => Fp5Model) n) : Prop :=
  ∃ i : Fin n,
    let t_i := transcriptPrefix tr i.val (Nat.le_of_lt i.isLt)
    let h_i := transcriptMsgAt tr i
    let c_i := transcriptChalAt tr i
    sumcheckDoomed deg σ₀ trueSum i.val t_i ∧
    ¬ sumcheckDoomed deg σ₀ trueSum (i.val + 1) (t_i.snoc h_i c_i)

/-- **Deterministic Non-Flip Soundness (`sumcheck_no_flip_implies_initial_eq`):**
Whenever an `n`-round degree-`deg` sumcheck transcript `tr` passes all round checks
(`scChecks deg σ₀ tr`), matches `trueSum (scChals tr)` at the end, and suffers NO round flip
(`¬ SumcheckHasFlip deg trueSum σ₀ tr`), the initial claim MUST equal `trueSum []`! -/
theorem sumcheck_no_flip_implies_initial_eq {deg : ℕ}
    {trueSum : List Fp5Model → Fp5Model} {σ₀ : Fp5Model} :
    ∀ {n : ℕ} (tr : Transcript Fp5Model[X] (fun _ => Fp5Model) n),
      scChecks deg σ₀ tr →
      scClaim σ₀ tr = trueSum (scChals tr) →
      ¬ SumcheckHasFlip deg trueSum σ₀ tr →
      σ₀ = trueSum []
  | 0, .nil, _, hclm, _ => hclm
  | m + 1, .snoc t h c, hchk, hclm, hnoFlip => by
    by_contra hne
    have hdoom0 : sumcheckDoomed deg σ₀ trueSum 0 .nil := sumcheckDoomed_nil hne
    have hstep : ∀ {k : ℕ} (tr : Transcript Fp5Model[X] (fun _ => Fp5Model) k),
        ¬ SumcheckHasFlip deg trueSum σ₀ tr →
        sumcheckDoomed deg σ₀ trueSum 0 .nil →
        sumcheckDoomed deg σ₀ trueSum k tr := by
      intro k tr
      induction tr with
      | nil => intro _ hd; exact hd
      | @snoc m' t' h' c' ih =>
        intro hnf hd0
        have hnf' : ¬ SumcheckHasFlip deg trueSum σ₀ t' := fun ⟨i, hi⟩ => by
          apply hnf
          refine ⟨i.castSucc, ?_⟩
          have hpre : transcriptPrefix (t'.snoc h' c') i.val (by omega) =
              transcriptPrefix t' i.val (Nat.le_of_lt i.isLt) :=
            transcriptPrefix_snoc_lt t' h' c' (Nat.le_of_lt i.isLt)
          have hne' : i.val ≠ m' := Nat.ne_of_lt i.isLt
          have hm : transcriptMsgAt (t'.snoc h' c') i.castSucc = transcriptMsgAt t' i := by
            simp [transcriptMsgAt, hne']
          have hc : transcriptChalAt (t'.snoc h' c') i.castSucc = transcriptChalAt t' i := by
            simp [transcriptChalAt, hne']
          simpa only [Fin.val_castSucc, hpre, hm, hc] using hi
        have hd_prev : sumcheckDoomed deg σ₀ trueSum m' t' := ih hnf' hd0
        by_contra hnd
        apply hnf
        refine ⟨Fin.last m', ?_⟩
        have hpre : transcriptPrefix (t'.snoc h' c') m' (Nat.le_succ m') = t' := by
          rw [transcriptPrefix_snoc_lt t' h' c' le_rfl, transcriptPrefix_self]
        have hm : transcriptMsgAt (t'.snoc h' c') (Fin.last m') = h' := by
          simp [transcriptMsgAt]
        have hc : transcriptChalAt (t'.snoc h' c') (Fin.last m') = c' := by
          simp [transcriptChalAt]
        simpa only [Fin.val_last, hpre, hm, hc] using ⟨hd_prev, hnd⟩
    have hdoomEnd := hstep (t.snoc h c) hnoFlip hdoom0
    exact hdoomEnd hchk hclm

/-- Exact per-round `RbrSound` probability bound for `SumcheckHasFlip` (`≤ deg / p^5` per round,
directly instantiating `hop4_gkr_layer_rbr_sound`). -/
theorem sumcheck_flip_rbr_bound {deg n : ℕ}
    {trueSum : List Fp5Model → Fp5Model} {honest : List Fp5Model → Fp5Model[X]}
    (spec : SumcheckSpec deg trueSum honest) (σ₀ : Fp5Model) :
    RbrSound n (sumcheckDoomed deg σ₀ trueSum)
      (fun _ => (deg : ℝ) / (Goldilocks.order : ℝ) ^ 5) :=
  hop4_gkr_layer_rbr_sound spec σ₀

/-! ## 2. Executable `recvSumcheckPolyWith` & Multi-Round Loop Refinement -/

/-- Convert a coefficient array `coeffs : Array GoldilocksExt5` into `Fp5Model[X]`. -/
noncomputable def polyOfCoeffsExt5 (coeffs : Array GoldilocksExt5) : Fp5Model[X] :=
  ∑ i : Fin coeffs.size, Polynomial.C (GoldilocksExt5.toModel coeffs[i]) * Polynomial.X ^ i.val

theorem natDegree_polyOfCoeffsExt5_le (coeffs : Array GoldilocksExt5) :
    (polyOfCoeffsExt5 coeffs).natDegree ≤ coeffs.size - 1 := by
  unfold polyOfCoeffsExt5
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine natDegree_mul_le.trans ?_
  have h1 : (Polynomial.C (GoldilocksExt5.toModel coeffs[i])).natDegree = 0 := natDegree_C _
  have h2 : (Polynomial.X ^ i.val : Fp5Model[X]).natDegree ≤ i.val := natDegree_X_pow_le _
  have hi := i.isLt
  omega

/-- Exact refinement of `Hop4Air.evalPolyHorner` to `(polyOfCoeffsExt5 coeffs).eval x.toModel`. -/
theorem evalPolyHorner_refines (coeffs : Array GoldilocksExt5) (x : GoldilocksExt5) :
    GoldilocksExt5.toModel (evalPolyHorner coeffs x) =
      (polyOfCoeffsExt5 coeffs).eval (GoldilocksExt5.toModel x) := by
  let xm := GoldilocksExt5.toModel x
  let step : GoldilocksExt5 → ℕ → GoldilocksExt5 := fun acc i =>
    (acc.mul x).add coeffs[coeffs.size - 1 - i]!
  have hrun : evalPolyHorner coeffs x = (List.range coeffs.size).foldl step GoldilocksExt5.zero := by
    unfold evalPolyHorner
    change (forIn (m := Id) [0:coeffs.size] GoldilocksExt5.zero
      (fun i acc => pure (ForInStep.yield (step acc i)))).run = _
    rw [range_zero_forIn_eq_list, list_forIn_id_yield_eq_foldl]
  rw [hrun]
  have hloop : ∀ (k : ℕ) (hk : k ≤ coeffs.size),
      GoldilocksExt5.toModel ((List.range k).foldl step GoldilocksExt5.zero) =
        ∑ j : Fin k,
          GoldilocksExt5.toModel (coeffs[coeffs.size - k + j.val]'(by omega)) * xm ^ j.val := by
    intro k
    induction k with
    | zero => intro _; simp [ext5_toModel_zero]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      rw [ext5_toModel_add, ext5_toModel_mul, ih (by omega), Finset.sum_mul,
        getElem!_pos coeffs (coeffs.size - 1 - k) (by omega), Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      rw [add_comm]
      congr 1
      · congr 1
        have heq0 : coeffs[coeffs.size - 1 - k]'(by omega) =
            coeffs[coeffs.size - (k + 1) + 0]'(by omega) := by
          congr 1; omega
        exact heq0
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hidx : coeffs.size - k + j.val = coeffs.size - (k + 1) + (j.val + 1) := by omega
        have heq : coeffs[coeffs.size - k + j.val]'(by omega) =
            coeffs[coeffs.size - (k + 1) + (j.val + 1)]'(by omega) := by
          congr 1
        rw [heq]; ring
  rw [hloop coeffs.size le_rfl]
  unfold polyOfCoeffsExt5
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Nat.sub_self, zero_add, eval_mul, eval_C, eval_pow, eval_X, xm]
  rfl

private theorem fin_sum_split_01 {deg : ℕ} (hdeg : 2 ≤ deg) (f : Fin (deg + 1) → Fp5Model) :
    (∑ i : Fin (deg + 1), f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
      ∑ i : Fin (deg + 1), if 2 ≤ i.val then f i else 0 := by
  let i0 : Fin (deg + 1) := ⟨0, by omega⟩
  let i1 : Fin (deg + 1) := ⟨1, by omega⟩
  have hterm : ∀ i : Fin (deg + 1),
      f i = (if i = i0 then f i0 else 0) +
            (if i = i1 then f i1 else 0) +
            (if 2 ≤ i.val then f i else 0) := fun i => by
    by_cases h0 : i = i0
    · rw [h0]; simp [i0, i1]
    · by_cases h1 : i = i1
      · rw [h1]; simp [i0, i1]
      · have h0' : i.val ≠ 0 := fun h => h0 (Fin.ext h)
        have h1' : i.val ≠ 1 := fun h => h1 (Fin.ext h)
        have h2 : 2 ≤ i.val := by omega
        simp [h0, h1, h2]
  conv_lhs =>
    arg 2; ext i; rw [hterm i]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private theorem getElem!_set!_ne {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hj : j < a.size) (hne : i ≠ j) : (a.set! i v)[j]! = a[j]! := by
  have hj' : j < (a.setIfInBounds i v).size := by simp [hj]
  rw [Array.set!_eq_setIfInBounds, getElem!_pos (a.setIfInBounds i v) j hj', getElem!_pos a j hj]
  exact Array.getElem_setIfInBounds_ne hj hne

private theorem getElem!_set!_self {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  have hi' : i < (a.setIfInBounds i v).size := by simp [hi]
  rw [Array.set!_eq_setIfInBounds, getElem!_pos (a.setIfInBounds i v) i hi']
  exact Array.getElem_setIfInBounds_self hi'

private theorem polyOfCoeffsExt5_eval_01_set1 {deg : ℕ} (hdeg2 : 2 ≤ deg)
    (coeffs0 : Array GoldilocksExt5) (hsz0 : coeffs0.size = deg + 1)
    (claim hiSumFin : GoldilocksExt5)
    (hhiSum : GoldilocksExt5.toModel hiSumFin =
      ∑ j : Fin (deg + 1), if 2 ≤ j.val then GoldilocksExt5.toModel coeffs0[j.val]! else 0) :
    let c0 := coeffs0[0]!
    let c1 := (claim.sub (c0.add c0)).sub hiSumFin
    let coeffsF := coeffs0.set! 1 c1
    (polyOfCoeffsExt5 coeffsF).eval 0 + (polyOfCoeffsExt5 coeffsF).eval 1 =
      GoldilocksExt5.toModel claim := by
  intro c0 c1 coeffsF
  have hszF : coeffsF.size = deg + 1 := by simp [coeffsF, hsz0]
  unfold polyOfCoeffsExt5
  rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  have hev0 : (∑ i : Fin coeffsF.size,
      (Polynomial.C (GoldilocksExt5.toModel coeffsF[i]) * Polynomial.X ^ i.val).eval (0 : Fp5Model)) =
      GoldilocksExt5.toModel coeffsF[0]! := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [getElem!_pos coeffsF 0 (by omega)]
    · intro i _ hi
      have hne0 : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [zero_pow hne0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hev1 : (∑ i : Fin coeffsF.size,
      (Polynomial.C (GoldilocksExt5.toModel coeffsF[i]) * Polynomial.X ^ i.val).eval (1 : Fp5Model)) =
      ∑ i : Fin (deg + 1), GoldilocksExt5.toModel coeffsF[i.val]! := by
    rw [← Equiv.sum_comp (finCongr hszF.symm)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [getElem!_pos coeffsF i.val (by omega)]
  rw [hev0, hev1, fin_sum_split_01 hdeg2 (fun i : Fin (deg + 1) => GoldilocksExt5.toModel coeffsF[i.val]!)]
  have hhiEq : (∑ i : Fin (deg + 1),
      if 2 ≤ i.val then GoldilocksExt5.toModel coeffsF[i.val]! else 0) =
      GoldilocksExt5.toModel hiSumFin := by
    rw [hhiSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj2 : 2 ≤ j.val
    · simp only [hj2, ↓reduceIte]
      have hne := getElem!_set!_ne coeffs0 1 j.val c1 (by omega) (by omega)
      exact congrArg GoldilocksExt5.toModel hne
    · simp [hj2]
  have hf0 : coeffsF[0]! = c0 :=
    getElem!_set!_ne coeffs0 1 0 c1 (by omega) (by decide)
  have hf1 : coeffsF[1]! = c1 :=
    getElem!_set!_self coeffs0 1 c1 (by omega)
  rw [hhiEq, hf0, hf1]
  simp only [c1]
  rw [ext5_toModel_sub, ext5_toModel_sub, ext5_toModel_add]
  ring

/-- **Single-Round Executable Sumcheck Refinement (`recvSumcheckPolyWith_refines`):**
Whenever `recvSumcheckPolyWith H deg claim cur ch = some (cur', ch', alpha, nextClaim)`,
there exists a concrete polynomial `q : Fp5Model[X]` with:
- `sumcheckRoundAccept deg (GoldilocksExt5.toModel claim) q` (`q.natDegree ≤ deg ∧ q(0) + q(1) = claim`), AND
- `q.eval (GoldilocksExt5.toModel alpha) = GoldilocksExt5.toModel nextClaim`! -/
theorem recvSumcheckPolyWith_refines {H : WhirHashOracle} {deg : ℕ} {claim : GoldilocksExt5}
    {cur cur' : TwoCursor} {ch ch' : V7Challenger} {alpha nextClaim : GoldilocksExt5}
    (h : recvSumcheckPolyWith H deg claim cur ch = some (cur', ch', alpha, nextClaim)) :
    2 ≤ deg ∧
    ∃ q : Fp5Model[X],
      sumcheckRoundAccept deg (GoldilocksExt5.toModel claim) q ∧
      q.eval (GoldilocksExt5.toModel alpha) = GoldilocksExt5.toModel nextClaim := by
  unfold recvSumcheckPolyWith at h
  by_cases hdeg : deg < 2
  · simp [hdeg] at h
  have hdeg2 : 2 ≤ deg := by omega
  simp only [hdeg, ↓reduceIte] at h
  -- Track loop invariant for `(c, coeffs, payload, hiSum)` over `i ∈ [0 .. deg + 1)`
  let body (i : ℕ) (st : TwoCursor × Array GoldilocksExt5 × ByteArray × GoldilocksExt5) :
      Option (TwoCursor × Array GoldilocksExt5 × ByteArray × GoldilocksExt5) :=
    if i != 1 then do
      let (c1, ci) ← st.1.readFrontExt5
      let coeffs' := st.2.1.set! i ci
      let payload' := GoldilocksExt5.pushBytes st.2.2.1 ci
      let hiSum' := if i ≥ 2 then st.2.2.2.add ci else st.2.2.2
      some (c1, coeffs', payload', hiSum')
    else
      some st
  have hforEq :
      forIn (m := Option) [0:deg + 1]
        (cur, Array.replicate (deg + 1) GoldilocksExt5.zero, ByteArray.empty, GoldilocksExt5.zero)
        (fun i __s =>
          if (i != 1) = true then do
            let __x ← __s.1.readFrontExt5
            if i ≥ 2 then
              pure (ForInStep.yield (__x.1, __s.2.1.set! i __x.2, GoldilocksExt5.pushBytes __s.2.2.1 __x.2, __s.2.2.2.add __x.2))
            else
              pure (ForInStep.yield (__x.1, __s.2.1.set! i __x.2, GoldilocksExt5.pushBytes __s.2.2.1 __x.2, __s.2.2.2))
          else
            pure (ForInStep.yield (__s.1, __s.2.1, __s.2.2.1, __s.2.2.2))) =
      (List.range (deg + 1)).foldlM (fun st i => body i st)
        (cur, Array.replicate (deg + 1) GoldilocksExt5.zero, ByteArray.empty, GoldilocksExt5.zero) := by
    rw [range_zero_forIn_eq_list]
    have heq : (fun i (__s : TwoCursor × Array GoldilocksExt5 × ByteArray × GoldilocksExt5) =>
        if (i != 1) = true then do
          let __x ← __s.1.readFrontExt5
          if i ≥ 2 then
            pure (ForInStep.yield (__x.1, __s.2.1.set! i __x.2, GoldilocksExt5.pushBytes __s.2.2.1 __x.2, __s.2.2.2.add __x.2))
          else
            pure (ForInStep.yield (__x.1, __s.2.1.set! i __x.2, GoldilocksExt5.pushBytes __s.2.2.1 __x.2, __s.2.2.2))
        else
          pure (ForInStep.yield (__s.1, __s.2.1, __s.2.2.1, __s.2.2.2))) =
      (fun i st => do let st' ← body i st; pure (ForInStep.yield st')) := by
      funext i st; dsimp only [body]
      by_cases hi : (i != 1) = true
      · simp only [hi, ↓reduceIte, bind_assoc]
        cases st.1.readFrontExt5 with
        | none => rfl
        | some p => by_cases h2 : i ≥ 2 <;> simp [h2]
      · simp [hi]
    rw [heq, list_forIn_yield_eq_foldlM]
  rw [hforEq] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨cFin, coeffs0, payloadFin, hiSumFin⟩, hfold, htail⟩
  rcases Option.bind_eq_some_iff.mp htail with ⟨⟨ch2, α⟩, _, hsome⟩
  injection hsome with htuple
  rcases Prod.mk.inj htuple with ⟨rfl, hrest1⟩
  rcases Prod.mk.inj hrest1 with ⟨rfl, hrest2⟩
  rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
  -- Prove invariant of `(List.range k).foldlM` for `k ≤ deg + 1`
  have hinv : ∀ (k : ℕ) (hk : k ≤ deg + 1) (st : TwoCursor × Array GoldilocksExt5 × ByteArray × GoldilocksExt5),
      (List.range k).foldlM (fun st i => body i st)
        (cur, Array.replicate (deg + 1) GoldilocksExt5.zero, ByteArray.empty, GoldilocksExt5.zero) = some st →
      st.2.1.size = deg + 1 ∧
      GoldilocksExt5.toModel st.2.2.2 =
        ∑ j : Fin k, if 2 ≤ j.val then GoldilocksExt5.toModel st.2.1[j.val]! else 0 := by
    intro k
    induction k with
    | zero =>
      intro _ st hs
      simp only [List.range_zero, List.foldlM_nil, pure, Option.some.injEq] at hs
      subst hs
      simp [ext5_toModel_zero]
    | succ k ih =>
      intro hk st hs
      rw [List.range_succ, List.foldlM_append] at hs
      rcases Option.bind_eq_some_iff.mp hs with ⟨stP, hP, hstep⟩
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at hstep
      have ⟨hszP, hsumP⟩ := ih (by omega) stP hP
      dsimp only [body] at hstep
      by_cases hk1 : k = 1
      · subst hk1
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        refine ⟨hszP, ?_⟩
        rw [Fin.sum_univ_castSucc, hsumP]
        simp
      · have hbne : (k != 1) = true := bne_iff_ne.mpr hk1
        simp only [hbne, ↓reduceIte] at hstep
        rcases Option.bind_eq_some_iff.mp hstep with ⟨⟨c1, ci⟩, _, hset⟩
        injection hset with hstEq
        subst hstEq
        have hszN : (stP.2.1.set! k ci).size = deg + 1 := by simp [hszP]
        refine ⟨hszN, ?_⟩
        have hgetOld : ∀ (j : Fin k), (stP.2.1.set! k ci)[j.val]! = stP.2.1[j.val]! := fun j =>
          getElem!_set!_ne stP.2.1 k j.val ci (by omega) (Nat.ne_of_gt j.isLt)
        have hgetNew : (stP.2.1.set! k ci)[k]! = ci :=
          getElem!_set!_self stP.2.1 k ci (by omega)
        dsimp only
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hpref : (∑ j : Fin k,
            if 2 ≤ j.val then GoldilocksExt5.toModel (stP.2.1.set! k ci)[j.val]! else 0) =
            GoldilocksExt5.toModel stP.2.2.2 := by
          rw [hsumP]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hgetOld j]
        rw [hpref, hgetNew]
        by_cases hk2 : 2 ≤ k
        · simp only [hk2, ↓reduceIte]
          rw [ext5_toModel_add]
        · simp [hk2]
  have ⟨hsz0, hhiSum⟩ := hinv (deg + 1) le_rfl _ hfold
  let c0 := coeffs0[0]!
  let c1 := (claim.sub (c0.add c0)).sub hiSumFin
  let coeffsF := coeffs0.set! 1 c1
  have hszF : coeffsF.size = deg + 1 := by simp [coeffsF, hsz0]
  refine ⟨hdeg2, polyOfCoeffsExt5 coeffsF, ⟨?_, ?_⟩, (evalPolyHorner_refines coeffsF α).symm⟩
  · exact (natDegree_polyOfCoeffsExt5_le coeffsF).trans (by rw [hszF]; omega)
  · exact polyOfCoeffsExt5_eval_01_set1 hdeg2 coeffs0 hsz0 claim hiSumFin hhiSum

/-- **Multi-Round Executable Sumcheck Loop Refinement (`sumcheckLoop_refines`):**
Extracts a genuine `Transcript Fp5Model[X] (fun _ => Fp5Model) n` from the exact `for _ in [0:n]`
loop calling `recvSumcheckPolyWith H deg` used in GKR, outer AIR, and shift-batching. -/
theorem sumcheckLoop_refines {H : WhirHashOracle} {deg : ℕ}
    (n : ℕ) {cur0 curEnd : TwoCursor} {ch0 chEnd : V7Challenger}
    {claim0 claimEnd : GoldilocksExt5} {alphas0 alphasEnd : Array GoldilocksExt5}
    (hloop :
      forIn (m := Option) [0:n] (cur0, ch0, claim0, alphas0)
        (fun _ st => do
          let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
          pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) =
      some (curEnd, chEnd, claimEnd, alphasEnd)) :
    alphasEnd.size = alphas0.size + n ∧
    ∃ tr : Transcript Fp5Model[X] (fun _ => Fp5Model) n,
      scChecks deg (GoldilocksExt5.toModel claim0) tr ∧
      scClaim (GoldilocksExt5.toModel claim0) tr = GoldilocksExt5.toModel claimEnd ∧
      scChals tr = ((alphasEnd.extract alphas0.size alphasEnd.size).map GoldilocksExt5.toModel).toList := by
  rw [range_zero_forIn_eq_list] at hloop
  let stepFn : (TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) → ℕ →
      Option (TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) :=
    fun st _ => do
      let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
      some (c', t', nextClaim, st.2.2.2.push α)
  have hfold : (List.range n).foldlM stepFn (cur0, ch0, claim0, alphas0) =
      some (curEnd, chEnd, claimEnd, alphasEnd) := by
    have hfun : (fun (_ : ℕ) (st : TwoCursor × V7Challenger × GoldilocksExt5 × Array GoldilocksExt5) => do
        let (c', t', α, nextClaim) ← recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1
        pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) =
      (fun i st => do let st' ← stepFn st i; pure (ForInStep.yield st')) := by
      funext _ st; dsimp only [stepFn]
      cases recvSumcheckPolyWith H deg st.2.2.1 st.1 st.2.1 <;> rfl
    rw [hfun, list_forIn_yield_eq_foldlM] at hloop
    exact hloop
  clear hloop
  induction n generalizing curEnd chEnd claimEnd alphasEnd with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, pure, Option.some.injEq] at hfold
    rcases Prod.mk.inj hfold with ⟨_, h1⟩
    rcases Prod.mk.inj h1 with ⟨_, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    refine ⟨by omega, .nil, trivial, rfl, ?_⟩
    simp [scChals]
  | succ k ih =>
    rw [List.range_succ, List.foldlM_append] at hfold
    rcases Option.bind_eq_some_iff.mp hfold with ⟨⟨cP, tP, clP, alP⟩, hP, hlast⟩
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, stepFn] at hlast
    rcases Option.bind_eq_some_iff.mp hlast with ⟨⟨c', t', α, nextCl⟩, hrecv, hsome⟩
    injection hsome with htu
    rcases Prod.mk.inj htu with ⟨rfl, h1⟩
    rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    obtain ⟨hszP, trP, hchkP, hclmP, hchalsP⟩ := ih hP
    obtain ⟨_, q, hacc, hev⟩ := recvSumcheckPolyWith_refines hrecv
    refine ⟨by simp [hszP]; omega, trP.snoc q (GoldilocksExt5.toModel α),
      ⟨hchkP, by rwa [hclmP]⟩, hev, ?_⟩
    rw [scChals, hchalsP]
    have hexPush : ((alP.push α).extract alphas0.size (alP.push α).size) =
        (alP.extract alphas0.size alP.size).push α := by
      apply Array.ext
      · simp [Array.size_extract]; omega
      · intro i hi1 hi2
        have hlt : i < alP.size - alphas0.size + 1 := by simp [Array.size_extract] at hi1; omega
        rw [Array.getElem_extract]
        by_cases hil : i < alP.size - alphas0.size
        · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt (by simp [Array.size_extract]; omega),
            Array.getElem_extract]
        · have hieq : i = alP.size - alphas0.size := by omega
          have hpos : alphas0.size + i = alP.size := by omega
          simp only [hpos, Array.getElem_push_eq]
          have hlen : (alP.extract alphas0.size alP.size).size = i := by simp [Array.size_extract]; omega
          simp only [← hlen, Array.getElem_push_eq]
    rw [hexPush, Array.map_push, Array.toList_push]

/-! ## 3. Coordinate-Degree `HasCoordDeg` & Automatic `SumcheckSpec` Builder -/

/-- A multivariate function `F : (Fin n → Fp5Model) → Fp5Model` has individual variable degree `≤ d`
if restricting along ANY coordinate `k : Fin n` yields a univariate polynomial of `natDegree ≤ d`. -/
def HasCoordDeg {n : ℕ} (d : ℕ) (F : (Fin n → Fp5Model) → Fp5Model) : Prop :=
  ∀ (x : Fin n → Fp5Model) (k : Fin n),
    ∃ p : Fp5Model[X], p.natDegree ≤ d ∧ ∀ t : Fp5Model, F (Function.update x k t) = p.eval t

theorem hasCoordDeg_mono {n d₁ d₂ : ℕ} {F : (Fin n → Fp5Model) → Fp5Model}
    (h : d₁ ≤ d₂) (hF : HasCoordDeg d₁ F) : HasCoordDeg d₂ F := fun x k =>
  let ⟨p, hd, hev⟩ := hF x k
  ⟨p, hd.trans h, hev⟩

theorem hasCoordDeg_const {n : ℕ} (c : Fp5Model) :
    HasCoordDeg (n := n) 0 (fun _ => c) := fun _ _ =>
  ⟨Polynomial.C c, by simp, fun _ => by simp⟩

theorem hasCoordDeg_coord {n : ℕ} (j : Fin n) :
    HasCoordDeg 1 (fun x : Fin n → Fp5Model => x j) := fun x k => by
  by_cases hjk : j = k
  · subst hjk
    exact ⟨Polynomial.X, natDegree_X_le, fun t => by simp⟩
  · exact ⟨Polynomial.C (x j), by simp, fun t => by simp [Function.update_of_ne hjk]⟩

theorem hasCoordDeg_of_isMultilinear {n : ℕ} {F : (Fin n → Fp5Model) → Fp5Model}
    (hF : IsMultilinear F) : HasCoordDeg 1 F := fun x k => by
  let a := F (Function.update x k 0)
  let b := F (Function.update x k 1)
  refine ⟨Polynomial.C a + Polynomial.C (b - a) * Polynomial.X, ?_, fun t => ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp)
  · rw [hF x k t, eval_add, eval_C, eval_mul, eval_C, eval_X]
    ring

theorem hasCoordDeg_add {n d₁ d₂ : ℕ} {F G : (Fin n → Fp5Model) → Fp5Model}
    (hF : HasCoordDeg d₁ F) (hG : HasCoordDeg d₂ G) :
    HasCoordDeg (max d₁ d₂) (fun x => F x + G x) := fun x k => by
  obtain ⟨p, hp, hpe⟩ := hF x k
  obtain ⟨q, hq, hqe⟩ := hG x k
  exact ⟨p + q, (natDegree_add_le p q).trans (max_le_max hp hq),
    fun t => by simp [hpe t, hqe t]⟩

theorem hasCoordDeg_sub {n d₁ d₂ : ℕ} {F G : (Fin n → Fp5Model) → Fp5Model}
    (hF : HasCoordDeg d₁ F) (hG : HasCoordDeg d₂ G) :
    HasCoordDeg (max d₁ d₂) (fun x => F x - G x) := fun x k => by
  obtain ⟨p, hp, hpe⟩ := hF x k
  obtain ⟨q, hq, hqe⟩ := hG x k
  exact ⟨p - q, (natDegree_sub_le p q).trans (max_le_max hp hq),
    fun t => by simp [hpe t, hqe t]⟩

theorem hasCoordDeg_mul {n d₁ d₂ : ℕ} {F G : (Fin n → Fp5Model) → Fp5Model}
    (hF : HasCoordDeg d₁ F) (hG : HasCoordDeg d₂ G) :
    HasCoordDeg (d₁ + d₂) (fun x => F x * G x) := fun x k => by
  obtain ⟨p, hp, hpe⟩ := hF x k
  obtain ⟨q, hq, hqe⟩ := hG x k
  exact ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun t => by simp [hpe t, hqe t]⟩

theorem hasCoordDeg_sum {n d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin n → Fp5Model) → Fp5Model) (hF : ∀ i ∈ s, HasCoordDeg d (F i)) :
    HasCoordDeg d (fun x => ∑ i ∈ s, F i x) := fun x k => by
  classical
  have hEx : ∀ i : ι, ∃ p : Fp5Model[X],
      p.natDegree ≤ d ∧ (i ∈ s → ∀ t : Fp5Model, F i (Function.update x k t) = p.eval t) := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨p, hp, hpe⟩ := hF i hi x k
      exact ⟨p, hp, fun _ => hpe⟩
    · exact ⟨0, Nat.zero_le d, fun hi' => absurd hi' hi⟩
  choose p hp hpe using hEx
  refine ⟨∑ i ∈ s, p i, natDegree_sum_le_of_forall_le s p fun i _ => hp i, fun t => ?_⟩
  rw [eval_finsetSum]
  exact Finset.sum_congr rfl fun i hi => hpe i hi t

/-- Embed a prefix `r : List Fp5Model` followed by Boolean suffix `b : Fin (n - r.length) → Bool`
into a full evaluation point `Fin n → Fp5Model`. -/
def extendPrefixBool (n : ℕ) (r : List Fp5Model) (b : Fin (n - r.length) → Bool) :
    Fin n → Fp5Model :=
  fun i =>
    if h : i.val < r.length then r[i.val]'h
    else bitF (b ⟨i.val - r.length, by omega⟩)

/-- `2 ≠ 0` in `Fp5Model` (since `Goldilocks.order = 2^64 - 2^32 + 1` is odd). -/
theorem two_ne_zero_fp5Model : (2 : Fp5Model) ≠ 0 := by
  intro h
  have h2 : (2 : Fp5Model) = Fp5Model.embedHom (2 : GoldilocksField) := by
    simp [map_ofNat]
  rw [h2, ← map_zero Fp5Model.embedHom] at h
  have hbase : (2 : GoldilocksField) = 0 := Fp5Model.embedHom.injective h
  have hval : ((2 : GoldilocksField).val) = 0 := by rw [hbase]; rfl
  have h2val : ((2 : GoldilocksField).val) = 2 := by
    change 2 % Goldilocks.order = 2
    decide
  omega

/-- Partial hypercube sum of `F : (Fin n → Fp5Model) → Fp5Model` after fixing the prefix `r`
of variables: `∑_{b ∈ {0,1}^{n - r.length}} F(r, b)` for `r.length ≤ n`, extended past length `n`
by `2^{-(r.length - n)} * F(r[0..n))` so that `SumcheckSpec` holds for EVERY `r : List Fp5Model`. -/
noncomputable def partialHypercubeSum {n : ℕ} (F : (Fin n → Fp5Model) → Fp5Model)
    (r : List Fp5Model) : Fp5Model :=
  if h : r.length ≤ n then
    ∑ b : Fin (n - r.length) → Bool, F (extendPrefixBool n r b)
  else
    ((2 : Fp5Model)⁻¹) ^ (r.length - n) * F (fun i => r[i.val]'(by omega))

theorem partialHypercubeSum_nil {n : ℕ} (F : (Fin n → Fp5Model) → Fp5Model) :
    partialHypercubeSum F [] = ∑ b : Fin n → Bool, F (fun i => bitF (b i)) := by
  unfold partialHypercubeSum
  simp only [List.length_nil, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1

theorem partialHypercubeSum_full {n : ℕ} (F : (Fin n → Fp5Model) → Fp5Model)
    (z : Fin n → Fp5Model) :
    partialHypercubeSum F (List.ofFn z) = F z := by
  unfold partialHypercubeSum
  have hlen : (List.ofFn z).length = n := List.length_ofFn
  simp only [hlen, le_refl, ↓reduceDIte]
  let b0 : Fin (n - (List.ofFn z).length) → Bool := fun i => False.elim (by have := i.isLt; omega)
  rw [Finset.sum_eq_single b0]
  · congr 1; funext i
    simp [extendPrefixBool, hlen, i.isLt]
  · intro b _ hb
    exfalso; apply hb; funext i; exact False.elim (by have := i.isLt; omega)
  · intro h; exact absurd (Finset.mem_univ b0) h

/-- **Automatic `SumcheckSpec` Builder (`sumcheckSpec_of_coordDeg`):**
For ANY `F : (Fin n → Fp5Model) → Fp5Model` with individual variable degree `≤ d` (`HasCoordDeg d F`),
there exists an honest round-polynomial oracle `honest` satisfying `SumcheckSpec d (partialHypercubeSum F) honest`! -/
theorem sumcheckSpec_of_coordDeg {n d : ℕ} {F : (Fin n → Fp5Model) → Fp5Model}
    (hF : HasCoordDeg d F) :
    ∃ honest : List Fp5Model → Fp5Model[X],
      SumcheckSpec d (partialHypercubeSum F) honest := by
  classical
  let polyAt (x : Fin n → Fp5Model) (k : Fin n) : Fp5Model[X] :=
    Classical.choose (hF x k)
  have hpolyAt_deg : ∀ x k, (polyAt x k).natDegree ≤ d := fun x k =>
    (Classical.choose_spec (hF x k)).1
  have hpolyAt_eval : ∀ x k t, F (Function.update x k t) = (polyAt x k).eval t := fun x k =>
    (Classical.choose_spec (hF x k)).2
  let honest : List Fp5Model → Fp5Model[X] := fun r =>
    if hlt : r.length < n then
      ∑ b : Fin (n - (r ++ [0]).length) → Bool,
        polyAt (extendPrefixBool n (r ++ [0]) b) ⟨r.length, hlt⟩
    else
      Polynomial.C (partialHypercubeSum F r * (2 : Fp5Model)⁻¹)
  refine ⟨honest, ?_, ?_, ?_⟩
  · -- `deg_le`
    intro r
    dsimp only [honest]
    split_ifs with hlt
    · exact natDegree_sum_le_of_forall_le _ _ fun b _ => hpolyAt_deg _ _
    · exact (natDegree_C _).le.trans (Nat.zero_le d)
  · -- `sum_bool`
    intro r
    dsimp only [honest]
    by_cases hlt : r.length < n
    · simp only [hlt, ↓reduceDIte, eval_finsetSum, ← Finset.sum_add_distrib]
      unfold partialHypercubeSum
      simp only [Nat.le_of_lt hlt, ↓reduceDIte]
      have hlen1 : (r ++ [0]).length = r.length + 1 := by simp
      have hsub : n - r.length = (n - (r ++ [0]).length) + 1 := by omega
      let e : Bool × (Fin (n - (r ++ [0]).length) → Bool) ≃ (Fin (n - r.length) → Bool) :=
        (Fin.consEquiv (fun _ : Fin ((n - (r ++ [0]).length) + 1) => Bool)).trans
          (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hsub.symm))
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_bool, add_comm]
      have hupd : ∀ bit : Bool,
          Function.update (extendPrefixBool n (r ++ [0]) b) ⟨r.length, hlt⟩ (bitF bit) =
            extendPrefixBool n r (e (bit, b)) := fun bit => by
        funext i
        by_cases hik : i = ⟨r.length, hlt⟩
        · subst hik
          simp only [Function.update_self, extendPrefixBool, lt_irrefl, ↓reduceDIte, Nat.sub_self, e]
          simp [Equiv.piCongrLeft', finCongr]
        · rw [Function.update_of_ne hik]
          have hne : i.val ≠ r.length := fun h => hik (Fin.ext h)
          unfold extendPrefixBool
          by_cases hil : i.val < r.length
          · have hil1 : i.val < (r ++ [0]).length := by omega
            simp only [hil, hil1, ↓reduceDIte, List.getElem_append_left hil]
          · have hnot1 : ¬ i.val < (r ++ [0]).length := by omega
            simp only [hil, hnot1, ↓reduceDIte]
            congr 1
            simp only [e, Equiv.trans_apply, Equiv.piCongrLeft'_apply, finCongr_symm,
              finCongr_apply]
            have hidx : Fin.cast hsub ⟨i.val - r.length, by omega⟩ =
                Fin.succ ⟨i.val - (r ++ [0]).length, by omega⟩ := by
              ext; simp; omega
            rw [hidx, Fin.consEquiv_apply, Fin.cons_succ]
      have h0 := hupd false; simp only [bitF_false] at h0
      have h1 := hupd true; simp only [bitF_true] at h1
      rw [← hpolyAt_eval _ _ 0, ← hpolyAt_eval _ _ 1, h0, h1, add_comm]
    · simp only [hlt, ↓reduceDIte, eval_C]
      have h2 := two_ne_zero_fp5Model
      calc partialHypercubeSum F r * (2 : Fp5Model)⁻¹ + partialHypercubeSum F r * (2 : Fp5Model)⁻¹
          = partialHypercubeSum F r * ((2 : Fp5Model) * (2 : Fp5Model)⁻¹) := by ring
        _ = partialHypercubeSum F r := by rw [mul_inv_cancel₀ h2, mul_one]
  · -- `eval_step`
    intro r α
    dsimp only [honest]
    by_cases hlt : r.length < n
    · simp only [hlt, ↓reduceDIte, eval_finsetSum]
      unfold partialHypercubeSum
      have hlen0 : (r ++ [0]).length = r.length + 1 := by simp
      have hlen1 : (r ++ [α]).length = r.length + 1 := by simp
      have hle1 : (r ++ [α]).length ≤ n := by omega
      simp only [hle1, ↓reduceDIte]
      let e : (Fin (n - (r ++ [0]).length) → Bool) ≃ (Fin (n - (r ++ [α]).length) → Bool) :=
        Equiv.piCongrLeft' (fun _ => Bool) (finCongr (by omega))
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hpolyAt_eval]
      congr 1; funext i
      by_cases hik : i = ⟨r.length, hlt⟩
      · subst hik
        have hltA : r.length < (r ++ [α]).length := by omega
        simp only [Function.update_self, extendPrefixBool, hltA, ↓reduceDIte]
        rw [List.getElem_append_right (le_refl _)]; simp
      · rw [Function.update_of_ne hik]
        have hne : i.val ≠ r.length := fun h => hik (Fin.ext h)
        unfold extendPrefixBool
        by_cases hil : i.val < r.length
        · have h1 : i.val < (r ++ [0]).length := by omega
          have h2 : i.val < (r ++ [α]).length := by omega
          simp only [h1, h2, ↓reduceDIte, List.getElem_append_left hil]
        · have h1 : ¬ i.val < (r ++ [0]).length := by omega
          have h2 : ¬ i.val < (r ++ [α]).length := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 1
          simp only [e, Equiv.piCongrLeft'_apply, finCongr_symm, finCongr_apply]
          congr 1
          ext; simp [hlen0, hlen1]
    · simp only [hlt, ↓reduceDIte, eval_C]
      unfold partialHypercubeSum
      have hnotLe1 : ¬ (r ++ [α]).length ≤ n := by simp; omega
      simp only [hnotLe1, ↓reduceDIte]
      by_cases heq : r.length = n
      · simp only [le_of_eq heq, ↓reduceDIte]
        let b0 : Fin (n - r.length) → Bool := fun i => False.elim (by have := i.isLt; omega)
        rw [Finset.sum_eq_single b0]
        · have hpow : (r ++ [α]).length - n = 1 := by simp; omega
          rw [hpow, pow_one, mul_comm]
          congr 2; funext i
          simp only [extendPrefixBool, show i.val < r.length by omega, ↓reduceDIte]
          exact (List.getElem_append_left (by omega)).symm
        · intro b _ hb
          exfalso; apply hb; funext i; exact False.elim (by have := i.isLt; omega)
        · intro h; exact absurd (Finset.mem_univ b0) h
      · have hgt : ¬ r.length ≤ n := by omega
        simp only [hgt, ↓reduceDIte]
        have hpow : (r ++ [α]).length - n = (r.length - n) + 1 := by simp; omega
        rw [hpow, pow_succ]
        have hFarg : (fun i : Fin n => r[i.val]'(by omega)) =
            (fun i : Fin n => (r ++ [α])[i.val]'(by simp; omega)) := by
          funext i
          exact (List.getElem_append_left (by omega)).symm
        rw [hFarg]
        ring

/-! ## 4. Multivariate Schwartz-Zippel Lemmas Over `Fp5Model` -/

/-- Single-variable linear separation: if `a ≠ 0` or `b ≠ 0` (here `b ≠ 0`), then
`a + λ * b = 0` holds on at most `1 / p^5` of challenges `λ ∈ Fp5Model`. -/
theorem linear_sep_schwartz_zippel {a b : Fp5Model} (hb : b ≠ 0) :
    FractionLE (fun lam : Fp5Model => a + lam * b = 0)
      ((1 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  have h := extraMask_betaMask_schwartz_zippel a b 0 0 hb
  refine h.mono_left fun lam hlam => ?_
  simpa [mul_zero, add_zero] using hlam

/-- Product-domain Schwartz-Zippel union bound: if `P x` implies `A x.1 ∨ B x.1 x.2` with
`FractionLE A ε₁`, `0 ≤ ε₂`, and `∀ a, ¬ A a → FractionLE (B a) ε₂`, then
`FractionLE P (ε₁ + ε₂)`. -/
theorem fractionLE_prod_union {α β : Type*} [Fintype α] [Fintype β]
    {P : α × β → Prop} {A : α → Prop} {B : α → β → Prop} {ε₁ ε₂ : ℝ}
    (hε₂ : 0 ≤ ε₂)
    (h1 : FractionLE A ε₁) (h2 : ∀ a, ¬ A a → FractionLE (B a) ε₂)
    (hsub : ∀ x, P x → A x.1 ∨ B x.1 x.2) :
    FractionLE P (ε₁ + ε₂) := by
  classical
  obtain ⟨S1, hS1card, hS1mem⟩ := h1
  have h2' : ∀ a, ¬ A a → ∃ S : Finset β,
      (S.card : ℝ) ≤ ε₂ * Fintype.card β ∧ ∀ b, B a b → b ∈ S := h2
  let S2 : α → Finset β := fun a =>
    if ha : ¬ A a then Classical.choose (h2' a ha) else ∅
  have hS2card : ∀ a, ((S2 a).card : ℝ) ≤ ε₂ * Fintype.card β := fun a => by
    dsimp only [S2]
    by_cases ha : A a
    · have hna : ¬ (¬ A a) := not_not.mpr ha
      simp only [hna, ↓reduceDIte, Finset.card_empty, Nat.cast_zero]
      positivity
    · simp only [ha]
      exact (Classical.choose_spec (h2' a ha)).1
  have hS2mem : ∀ a b, ¬ A a → B a b → b ∈ S2 a := fun a b ha hb => by
    dsimp only [S2]
    simp only [ha]
    exact (Classical.choose_spec (h2' a ha)).2 b hb
  let fSig : (Σ _ : α, β) ↪ α × β :=
    ⟨fun p => (p.1, p.2), fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl⟩
  let bad2 : Finset (α × β) := (Finset.univ.sigma S2).map fSig
  let bad : Finset (α × β) := (S1 ×ˢ Finset.univ) ∪ bad2
  refine ⟨bad, ?_, fun ⟨a, b⟩ hP => ?_⟩
  · have hcard1 : ((S1 ×ˢ (Finset.univ : Finset β)).card : ℝ) ≤
        ε₁ * (Fintype.card (α × β) : ℝ) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_prod]
      push_cast
      calc (S1.card : ℝ) * (Fintype.card β : ℝ)
          ≤ (ε₁ * (Fintype.card α : ℝ)) * (Fintype.card β : ℝ) :=
            mul_le_mul_of_nonneg_right hS1card (Nat.cast_nonneg _)
        _ = ε₁ * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by ring
    have hcard2 : (bad2.card : ℝ) ≤ ε₂ * (Fintype.card (α × β) : ℝ) := by
      have hbad2 : bad2.card = ∑ a : α, (S2 a).card := by
        simp [bad2, Finset.card_map, Finset.card_sigma]
      rw [hbad2, Nat.cast_sum, Fintype.card_prod]
      push_cast
      calc (∑ a : α, ((S2 a).card : ℝ))
          ≤ ∑ _a : α, (ε₂ * (Fintype.card β : ℝ)) :=
            Finset.sum_le_sum fun a _ => hS2card a
        _ = (Fintype.card α : ℝ) * (ε₂ * (Fintype.card β : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ε₂ * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by ring
    have hunion : (bad.card : ℝ) ≤
        ((S1 ×ˢ (Finset.univ : Finset β)).card : ℝ) + (bad2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le (S1 ×ˢ Finset.univ) bad2
    linarith
  · rcases hsub (a, b) hP with hA | hB
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hS1mem a hA, Finset.mem_univ b⟩)
    · by_cases hA' : A a
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hS1mem a hA', Finset.mem_univ b⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a, hS2mem a b hA' hB⟩, rfl⟩)

/-- **Multilinear Schwartz-Zippel Theorem over `Fp5Model^k` (`≤ k / p^5`):**
For ANY `f : (Fin k → Bool) → Fp5Model` that is not identically zero (`∃ b, f b ≠ 0`),
the fraction of points `z : Fin k → Fp5Model` at which `mleEval f z = 0` is at most
`k / (Goldilocks.order : ℝ) ^ 5`! -/
theorem mle_schwartz_zippel :
    ∀ {k : ℕ} {f : (Fin k → Bool) → Fp5Model},
      (∃ b : Fin k → Bool, f b ≠ 0) →
      FractionLE (fun z : Fin k → Fp5Model => Multilinear.mleEval f z = 0)
        ((k : ℝ) / (Goldilocks.order : ℝ) ^ 5)
  | 0, f, ⟨b, hb⟩ => by
    refine ⟨∅, by simp, fun z hz => ?_⟩
    have hbEq : b = Fin.elim0 := funext fun i => Fin.elim0 i
    have hval : Multilinear.mleEval f z = f b := by
      unfold Multilinear.mleEval
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {b} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext i; exact Fin.elim0 i
      rw [huniv, Finset.sum_singleton, eqPoly_zero, mul_one]
    exact absurd (hval.symm.trans hz) hb
  | k + 1, f, ⟨b, hb⟩ => by
    classical
    let f0 : (Fin k → Bool) → Fp5Model := fun b' => f (Fin.cons false b')
    let f1 : (Fin k → Bool) → Fp5Model := fun b' => f (Fin.cons true b')
    have hsplit : ∀ z : Fin (k + 1) → Fp5Model,
        Multilinear.mleEval f z =
          (1 - z 0) * Multilinear.mleEval f0 (z ∘ Fin.succ) +
          z 0 * Multilinear.mleEval f1 (z ∘ Fin.succ) := fun z => by
      have hz : z = Fin.cons (z 0) (z ∘ Fin.succ) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      conv_lhs => rw [hz]
      rw [← mleEval_foldFirst (z 0) f (z ∘ Fin.succ)]
      unfold Multilinear.foldFirst
      exact mleEval_linear (1 - z 0) (z 0) f0 f1 (z ∘ Fin.succ)
    -- At least one of `f0`, `f1` is nonzero at `b ∘ Fin.succ`
    have hne01 : (∃ b', f0 b' ≠ 0) ∨ (∃ b', f1 b' ≠ 0) := by
      cases hb0 : b 0
      · left; refine ⟨b ∘ Fin.succ, ?_⟩
        have : Fin.cons false (b ∘ Fin.succ) = b := by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [hb0]
        simpa [f0, this] using hb
      · right; refine ⟨b ∘ Fin.succ, ?_⟩
        have : Fin.cons true (b ∘ Fin.succ) = b := by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [hb0]
        simpa [f1, this] using hb
    -- By IH, the nonzero half vanishes on a set `S_tail` of size `≤ k / p^5 * (p^5)^k`
    have hTail : ∃ S : Finset (Fin k → Fp5Model),
        (S.card : ℝ) ≤ ((k : ℝ) / (Goldilocks.order : ℝ) ^ 5) * Fintype.card (Fin k → Fp5Model) ∧
        ∀ z' : Fin k → Fp5Model, z' ∉ S →
          Multilinear.mleEval f0 z' ≠ 0 ∨ Multilinear.mleEval f1 z' ≠ 0 := by
      rcases hne01 with h0 | h1
      · obtain ⟨S, hSc, hSm⟩ := mle_schwartz_zippel h0
        exact ⟨S, hSc, fun z' hz' => Or.inl (fun h => hz' (hSm z' h))⟩
      · obtain ⟨S, hSc, hSm⟩ := mle_schwartz_zippel h1
        exact ⟨S, hSc, fun z' hz' => Or.inr (fun h => hz' (hSm z' h))⟩
    obtain ⟨STail, hSTailCard, hSTailGood⟩ := hTail
    let e : (Fin (k + 1) → Fp5Model) ≃ Fp5Model × (Fin k → Fp5Model) :=
      { toFun := fun z => (z 0, z ∘ Fin.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun z => funext fun i => Fin.cases (by simp) (fun j => by simp) i
        right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun j => by simp) }
    let badSet : Finset (Fin (k + 1) → Fp5Model) :=
      Finset.univ.filter fun z => Multilinear.mleEval f z = 0
    refine ⟨badSet, ?_, fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
    -- Partition `badSet` into `z ∘ Fin.succ ∈ STail` and `z ∘ Fin.succ ∉ STail`
    let badA := badSet.filter fun z => z ∘ Fin.succ ∈ STail
    let badB := badSet.filter fun z => z ∘ Fin.succ ∉ STail
    have hpart : badSet.card = badA.card + badB.card :=
      (Finset.card_filter_add_card_filter_not (s := badSet) (p := fun z => z ∘ Fin.succ ∈ STail)).symm
    have hcardA : badA.card ≤ Fintype.card Fp5Model * STail.card := by
      have hfiberA : ∀ z' : Fin k → Fp5Model,
          (badA.filter fun z => z ∘ Fin.succ = z').card ≤ Fintype.card Fp5Model := fun z' => by
        let S := badA.filter fun z => z ∘ Fin.succ = z'
        have hinj : Function.Injective (fun x : S => x.1 0) := by
          intro x y hxy
          apply Subtype.ext
          have hx : x.1 ∘ Fin.succ = z' := (Finset.mem_filter.mp x.2).2
          have hy : y.1 ∘ Fin.succ = z' := (Finset.mem_filter.mp y.2).2
          funext i
          refine Fin.cases hxy (fun j => ?_) i
          exact (congrFun hx j).trans (congrFun hy j).symm
        have hle := Fintype.card_le_of_injective (fun x : S => x.1 0) hinj
        rwa [Fintype.card_coe] at hle
      calc badA.card
          = ∑ z' ∈ STail, (badA.filter fun z => z ∘ Fin.succ = z').card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext z
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun hz => ⟨z ∘ Fin.succ, (Finset.mem_filter.mp hz).2, hz, rfl⟩,
                fun ⟨_, _, hz, _⟩ => hz⟩
            · intro a _ b' _ hab
              exact Finset.disjoint_left.mpr fun z hza hzb =>
                hab ((Finset.mem_filter.mp hza).2.symm.trans (Finset.mem_filter.mp hzb).2)
        _ ≤ ∑ _z' ∈ STail, Fintype.card Fp5Model := Finset.sum_le_sum fun z' _ => hfiberA z'
        _ = Fintype.card Fp5Model * STail.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcardB : badB.card ≤ Fintype.card (Fin k → Fp5Model) := by
      -- For each `z' ∉ STail`, at most ONE `z₀ ∈ Fp5Model` makes `(1 - z₀)*a + z₀*b = 0`!
      have hfiber : ∀ z' : Fin k → Fp5Model,
          (badB.filter fun z => z ∘ Fin.succ = z').card ≤ 1 := fun z' => by
        rw [Finset.card_le_one]
        intro z1 hz1 z2 hz2
        rcases Finset.mem_filter.mp hz1 with ⟨hz1B, hz1eq⟩
        rcases Finset.mem_filter.mp hz2 with ⟨hz2B, hz2eq⟩
        rcases Finset.mem_filter.mp hz1B with ⟨hz1S, hz1Not⟩
        rcases Finset.mem_filter.mp hz2B with ⟨hz2S, _⟩
        have hv1 : Multilinear.mleEval f z1 = 0 := (Finset.mem_filter.mp hz1S).2
        have hv2 : Multilinear.mleEval f z2 = 0 := (Finset.mem_filter.mp hz2S).2
        rw [hsplit z1, hz1eq] at hv1
        rw [hsplit z2, hz2eq] at hv2
        set a := Multilinear.mleEval f0 z'
        set b' := Multilinear.mleEval f1 z'
        have hab : a ≠ 0 ∨ b' ≠ 0 := hSTailGood z' (hz1eq ▸ hz1Not)
        have hz0Eq : z1 0 = z2 0 := by
          have hdiff : (z1 0 - z2 0) * (b' - a) = 0 := by linear_combination hv1 - hv2
          rcases mul_eq_zero.mp hdiff with h0 | hba
          · exact sub_eq_zero.mp h0
          · have hba' : b' = a := sub_eq_zero.mp hba
            rw [hba'] at hv1
            have ha0 : a = 0 := by linear_combination hv1
            rcases hab with ha | hb'
            · exact absurd ha0 ha
            · exact absurd (hba'.trans ha0) hb'
        funext i
        refine Fin.cases hz0Eq (fun j => ?_) i
        exact (congrFun hz1eq j).trans (congrFun hz2eq j).symm
      calc badB.card
          = ∑ z' : Fin k → Fp5Model, (badB.filter fun z => z ∘ Fin.succ = z').card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext z; simp
            · intro a _ b' _ hab
              exact Finset.disjoint_left.mpr fun z hza hzb =>
                hab ((Finset.mem_filter.mp hza).2.symm.trans (Finset.mem_filter.mp hzb).2)
        _ ≤ ∑ _z' : Fin k → Fp5Model, 1 := Finset.sum_le_sum fun z' _ => hfiber z'
        _ = Fintype.card (Fin k → Fp5Model) := by simp
    have hcardF : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
      rw [Fp5Model.card_fp5Model]; push_cast; rfl
    have hcardProd : (Fintype.card (Fin (k + 1) → Fp5Model) : ℝ) =
        (Fintype.card Fp5Model : ℝ) * (Fintype.card (Fin k → Fp5Model) : ℝ) := by
      have : Fintype.card (Fin (k + 1) → Fp5Model) =
          Fintype.card Fp5Model * Fintype.card (Fin k → Fp5Model) := by
        rw [Fintype.card_congr e, Fintype.card_prod]
      exact_mod_cast this
    have hordPos : (0 : ℝ) < (Goldilocks.order : ℝ) := by norm_num [Goldilocks.order]
    have hpos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := pow_pos hordPos 5
    have hA_R : (badA.card : ℝ) ≤ (Fintype.card Fp5Model : ℝ) * (STail.card : ℝ) := by
      exact_mod_cast hcardA
    have hB_R : (badB.card : ℝ) ≤ (Fintype.card (Fin k → Fp5Model) : ℝ) := by
      exact_mod_cast hcardB
    calc (badSet.card : ℝ)
        = (badA.card : ℝ) + (badB.card : ℝ) := by exact_mod_cast hpart
      _ ≤ (Fintype.card Fp5Model : ℝ) * (STail.card : ℝ) +
          (Fintype.card (Fin k → Fp5Model) : ℝ) := add_le_add hA_R hB_R
      _ ≤ (Fintype.card Fp5Model : ℝ) *
            (((k : ℝ) / (Goldilocks.order : ℝ) ^ 5) * Fintype.card (Fin k → Fp5Model)) +
          (Fintype.card (Fin k → Fp5Model) : ℝ) := by
            gcongr
      _ = (((k + 1 : ℕ) : ℝ) / (Goldilocks.order : ℝ) ^ 5) *
            Fintype.card (Fin (k + 1) → Fp5Model) := by
            rw [hcardProd, hcardF]
            push_cast
            field_simp [hpos.ne', hordPos.ne']

/-- **Bilinear `foldQuad` Schwartz-Zippel (`≤ 2 / p^5`):**
If ANY of the 4 entries `(a0, a1, a2, a3)` is nonzero, the fraction of `(z0, z1) ∈ Fp5Model^2`
making `(1 - z1)*((1 - z0)*a0 + z0*a1) + z1*((1 - z0)*a2 + z0*a3) = 0` is `≤ 2 / p^5`! -/
theorem foldQuad_schwartz_zippel {a0 a1 a2 a3 : Fp5Model}
    (hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0) :
    FractionLE
      (fun z : Fin 2 → Fp5Model =>
        (1 - z 1) * ((1 - z 0) * a0 + z 0 * a1) + z 1 * ((1 - z 0) * a2 + z 0 * a3) = 0)
      ((2 : ℝ) / (Goldilocks.order : ℝ) ^ 5) := by
  let f : (Fin 2 → Bool) → Fp5Model := fun b =>
    match b 0, b 1 with
    | false, false => a0
    | true, false => a1
    | false, true => a2
    | true, true => a3
  have hfne : ∃ b : Fin 2 → Bool, f b ≠ 0 := by
    rcases hne with h | h | h | h
    · exact ⟨fun _ => false, h⟩
    · exact ⟨fun i => i.val == 0, by simpa [f] using h⟩
    · exact ⟨fun i => i.val == 1, by simpa [f] using h⟩
    · exact ⟨fun _ => true, h⟩
  have hsz := mle_schwartz_zippel hfne
  refine hsz.mono_left fun z hz => ?_
  have heq : Multilinear.mleEval f z =
      (1 - z 1) * ((1 - z 0) * a0 + z 0 * a1) + z 1 * ((1 - z 0) * a2 + z 0 * a3) := by
    unfold Multilinear.mleEval Multilinear.eqPoly
    let e2 : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p i => if i.val = 0 then p.1 else p.2
        invFun := fun b => (b 0, b 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun b => funext fun i => by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [Fin.prod_univ_two, e2, Equiv.coe_fn_mk, Fin.val_zero, ↓reduceIte, Fin.val_one,
      one_ne_zero, f, bitF_false, bitF_true]
    ring
  rw [heq]
  exact hz

/-! ## 5. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.sumcheck_no_flip_implies_initial_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sumcheck_no_flip_implies_initial_eq

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.sumcheckLoop_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sumcheckLoop_refines

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.sumcheckSpec_of_coordDeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sumcheckSpec_of_coordDeg

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.mle_schwartz_zippel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mle_schwartz_zippel

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.foldQuad_schwartz_zippel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldQuad_schwartz_zippel

end Cryptix.CertiWHIR.Exec.TraceExtract
