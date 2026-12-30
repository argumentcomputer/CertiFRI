import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.WhirOpenMap

/-!
# WHIR Phase 3g: Round Glue / Final Horner & Terminal Tail Check (`WhirPhase3g`)

Proves:
1. Pure verifier bridge lemmas:
   - `univariateWeightEval_eq_foldl` and `evalGluedWeight_eq_foldl` / `evalGluedWeight_append`
   - `foldEvalStep_eq` and `mleEval_eq_foldl`
   - `glueOod_and_queries_match` (matches `verifyWhirCoreWith` step 5 glue loops via `powersExt5_spec`)
   - `finalHorner_loop_match` (matches `verifyWhirCoreWith` step 5 final Horner check)
2. `Phase3gSlices` & `peel_phase3g` (splits the 132 instructions of `emitPhase3g`).
3. `phase3g_round_spec` (`pcs.phase3g → pcs.phase3b + 1`):
   - non-final (`r + 1 < sp.numRounds`): samples `shiftRand`, glues 2 next OODs + `qCount` folded
     queries into `glued` & `claim`, copies `nextRootW → curRootW`, increments `rCur`.
   - final (`r + 1 = sp.numRounds`): checks `roundFvs[i] == evalUnivariateHorner residual roundYs[i]`
     for all `i < qCount`, increments `rCur`.
4. `phase3g_tail_spec` (`pcs.phase3g + 58 → HaltAccept`):
   - runs `sp.fln` terminal deg-2 sumcheck rounds (`runSumcheckRoundsWith`),
   - computes `eqEval zWhir fullPoint` + `evalGluedWeight fullPoint glued eqW`,
   - folds `residual` along `tail` (`mleEval residual tail`),
   - asserts `claimFin = termW.mul resEval`!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. Pure Verifier Bridge Lemmas (`univariateWeightEval`, `evalGluedWeight`, `mleEval`) -/

/-- Step accumulator for `univariateWeightEval` over `fullPoint[start .. stop)`. -/
def pwLoopFold (fullPoint : Array GoldilocksExt5) (start count : Nat)
    (acc y : GoldilocksExt5) : GoldilocksExt5 × GoldilocksExt5 :=
  (List.range' start count).foldl
    (fun (p : GoldilocksExt5 × GoldilocksExt5) (j : Nat) =>
      let sj := fullPoint[j]!
      let term := (GoldilocksExt5.one.sub sj).add (sj.mul p.2)
      (term.mul p.1, p.2.mul p.2))
    (acc, y)

private theorem ext5_mul_comm (a b : GoldilocksExt5) : a.mul b = b.mul a := by
  apply toModel_injective; simp only [ext5_toModel_mul]; ring

/-- `univariateWeightEval z (fullPoint.extract start fullPoint.size)` equals `(pwLoopFold ...).1`. -/
theorem univariateWeightEval_extract_eq (z : GoldilocksExt5) (fullPoint : Array GoldilocksExt5)
    (start : Nat) (hstart : start ≤ fullPoint.size) :
    univariateWeightEval z (fullPoint.extract start fullPoint.size) =
      (pwLoopFold fullPoint start (fullPoint.size - start) GoldilocksExt5.one z).1 := by
  unfold univariateWeightEval pwLoopFold
  dsimp only
  rw [← Array.forIn_toList, List.forIn_pure_yield_eq_foldl]
  have hlen : (fullPoint.extract start fullPoint.size).toList.length = fullPoint.size - start := by
    rw [Array.length_toList, Array.size_extract]; omega
  have hstep : ∀ (n : Nat) (s0 : Nat) (hs : s0 + n ≤ fullPoint.size) (acc y : GoldilocksExt5),
      ((fullPoint.extract s0 (s0 + n)).toList.foldl
        (fun (p : GoldilocksExt5 × GoldilocksExt5) (sj : GoldilocksExt5) =>
          (p.1.mul ((GoldilocksExt5.one.sub sj).add (sj.mul p.2)), p.2.mul p.2)) (acc, y)) =
      (List.range' s0 n).foldl
        (fun (p : GoldilocksExt5 × GoldilocksExt5) (j : Nat) =>
          let sj := fullPoint[j]!
          (((GoldilocksExt5.one.sub sj).add (sj.mul p.2)).mul p.1, p.2.mul p.2)) (acc, y) := by
    intro n; induction n with
    | zero =>
      intro s0 _ acc y
      have he : (fullPoint.extract s0 (s0 + 0)).toList = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [Array.length_toList, Array.size_extract]; omega
      rw [he]; rfl
    | succ k ih =>
      intro s0 hs acc y
      have hcons : (fullPoint.extract s0 (s0 + (k + 1))).toList =
          fullPoint[s0]! :: (fullPoint.extract (s0 + 1) ((s0 + 1) + k)).toList := by
        apply List.ext_getElem
        · simp only [Array.length_toList, Array.size_extract, List.length_cons]; omega
        · intro idx hi1 hi2
          cases idx with
          | zero =>
            simp only [Array.getElem_toList, Array.getElem_extract, List.getElem_cons_zero, Nat.add_zero]
            exact (getElem!_pos fullPoint s0 (by omega)).symm
          | succ j =>
            simp only [Array.getElem_toList, Array.getElem_extract, List.getElem_cons_succ]
            congr 1; omega
      rw [hcons, List.foldl_cons, List.range'_succ, List.foldl_cons]
      rw [ext5_mul_comm acc]
      exact ih (s0 + 1) (by omega) _ _
  have h1 := hstep (fullPoint.size - start) start (by omega) GoldilocksExt5.one z
  rw [show start + (fullPoint.size - start) = fullPoint.size by omega] at h1
  exact congrArg Prod.fst h1

/-- `evalGluedWeight fullPoint glued baseW` equals a clean `List.range'` fold when all
`foldStart ≤ fullPoint.size`. -/
theorem evalGluedWeight_eq_foldl (fullPoint : Array GoldilocksExt5) (glued : Array GluedClaim)
    (baseW : GoldilocksExt5) (hfs : ∀ i (hi : i < glued.size), (glued[i]'hi).foldStart ≤ fullPoint.size) :
    evalGluedWeight fullPoint glued baseW =
      some ((List.range' 0 glued.size).foldl
        (fun acc i =>
          let g := glued[i]!
          acc.add (g.scalar.mul (univariateWeightEval g.point (fullPoint.extract g.foldStart fullPoint.size))))
        baseW) := by
  unfold evalGluedWeight
  dsimp only
  rw [← Array.forIn_toList]
  have hgen : ∀ (k : Nat) (hk : k ≤ glued.size) (acc : GoldilocksExt5),
      (forIn (m := Option) (glued.toList.drop (glued.size - k)) acc fun g r => do
        if g.foldStart > fullPoint.size then failure
        pure (ForInStep.yield (r.add (g.scalar.mul
          (univariateWeightEval g.point (fullPoint.extract g.foldStart fullPoint.size)))))) =
      some ((List.range' (glued.size - k) k).foldl
        (fun acc i =>
          let g := glued[i]!
          acc.add (g.scalar.mul (univariateWeightEval g.point (fullPoint.extract g.foldStart fullPoint.size))))
        acc) := by
    intro k; induction k with
    | zero =>
      intro _ acc
      have hd : glued.toList.drop (glued.size - 0) = [] :=
        List.drop_eq_nil_of_le (by rw [Array.length_toList]; omega)
      rw [hd]; rfl
    | succ r ih =>
      intro hle acc
      set idx := glued.size - (r + 1)
      have hidxLt : idx < glued.size := by omega
      have hdrop : glued.toList.drop idx = (glued[idx]'hidxLt) :: glued.toList.drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; omega), Array.getElem_toList]
      rw [hdrop, List.forIn_cons, List.range'_succ, List.foldl_cons]
      have hnotGt : ¬((glued[idx]'hidxLt).foldStart > fullPoint.size) := by
        have := hfs idx hidxLt; omega
      simp only [hnotGt, ↓reduceIte, option_pure_bind]
      rw [getElem!_pos glued idx hidxLt, show idx + 1 = glued.size - r by omega]
      exact ih (by omega) _
  have h0 := hgen glued.size (le_refl _) baseW
  rw [Nat.sub_self, List.drop_zero] at h0
  rw [h0]; rfl

/-- `evalGluedWeight` over `g1 ++ g2` splits cleanly into `g1` then `g2`! -/
theorem evalGluedWeight_append (fullPoint : Array GoldilocksExt5) (g1 g2 : Array GluedClaim)
    (baseW : GoldilocksExt5)
    (h1 : ∀ i (hi : i < g1.size), (g1[i]'hi).foldStart ≤ fullPoint.size)
    (h2 : ∀ i (hi : i < g2.size), (g2[i]'hi).foldStart ≤ fullPoint.size) :
    evalGluedWeight fullPoint (g1 ++ g2) baseW =
      (evalGluedWeight fullPoint g1 baseW >>= fun w1 => evalGluedWeight fullPoint g2 w1) := by
  have hall : ∀ i (hi : i < (g1 ++ g2).size), ((g1 ++ g2)[i]'hi).foldStart ≤ fullPoint.size := by
    intro i hi
    by_cases hlt : i < g1.size
    · rw [Array.getElem_append_left hlt]; exact h1 i hlt
    · rw [Array.getElem_append_right (by omega)]
      exact h2 (i - g1.size) (by simp only [Array.size_append] at hi; omega)
  rw [evalGluedWeight_eq_foldl fullPoint (g1 ++ g2) baseW hall,
    evalGluedWeight_eq_foldl fullPoint g1 baseW h1, option_bind_some,
    evalGluedWeight_eq_foldl fullPoint g2 _ h2]
  apply congrArg some
  have hrg : ∀ (s m n : Nat), List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n := by
    intro s m; induction m generalizing s with
    | zero => intro n; simp
    | succ k ih =>
      intro n; rw [Nat.succ_add, List.range'_succ, List.range'_succ, List.cons_append, ih (s + 1) n,
        show s + 1 + k = s + (k + 1) by omega]
  rw [Array.size_append, hrg 0 g1.size g2.size, Nat.zero_add, List.foldl_append]
  have hL : ∀ (n : Nat) (s0 : Nat) (hs : s0 + n ≤ g1.size) (acc : GoldilocksExt5),
      (List.range' s0 n).foldl (fun a i =>
        let g := (g1 ++ g2)[i]!
        a.add (g.scalar.mul (univariateWeightEval g.point (fullPoint.extract g.foldStart fullPoint.size)))) acc =
      (List.range' s0 n).foldl (fun a i =>
        let g := g1[i]!
        a.add (g.scalar.mul (univariateWeightEval g.point (fullPoint.extract g.foldStart fullPoint.size)))) acc := by
    intro n; induction n with
    | zero => intro _ _ _; simp only [List.range'_zero, List.foldl_nil]
    | succ k ih =>
      intro s0 hs acc
      rw [List.range'_succ, List.foldl_cons, List.foldl_cons]
      have hget : (g1 ++ g2)[s0]! = g1[s0]! := by
        rw [getElem!_pos (g1 ++ g2) s0 (by rw [Array.size_append]; omega),
          getElem!_pos g1 s0 (by omega), Array.getElem_append_left (by omega)]
      rw [hget]; exact ih (s0 + 1) (by omega) _
  have hR : ∀ (n : Nat) (s0 : Nat) (hs : s0 + n ≤ g2.size) (acc : GoldilocksExt5),
      (List.range' (g1.size + s0) n).foldl (fun a i =>
        let g := (g1 ++ g2)[i]!
        a.add (g.scalar.mul (univariateWeightEval g.point (fullPoint.extract g.foldStart fullPoint.size)))) acc =
      (List.range' s0 n).foldl (fun a i =>
        let g := g2[i]!
        a.add (g.scalar.mul (univariateWeightEval g.point (fullPoint.extract g.foldStart fullPoint.size)))) acc := by
    intro n; induction n with
    | zero => intro _ _ _; simp only [List.range'_zero, List.foldl_nil]
    | succ k ih =>
      intro s0 hs acc
      rw [List.range'_succ, List.range'_succ, List.foldl_cons, List.foldl_cons]
      have hget : (g1 ++ g2)[g1.size + s0]! = g2[s0]! := by
        rw [getElem!_pos (g1 ++ g2) (g1.size + s0) (by rw [Array.size_append]; omega),
          getElem!_pos g2 s0 (by omega), Array.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
      rw [hget, show g1.size + s0 + 1 = g1.size + (s0 + 1) by omega]
      exact ih (s0 + 1) (by omega) _
  rw [hL g1.size 0 (by omega) baseW, show g1.size = g1.size + 0 by omega]
  exact hR g2.size 0 (by omega) _

/-- Exact characterization of one `foldEvalStep` on an array of size `2 * half` (`half > 0`). -/
theorem foldEvalStep_eq (evals : Array GoldilocksExt5) (half : Nat) (α : GoldilocksExt5)
    (hh : 0 < half) (hsz : evals.size = 2 * half) :
    foldEvalStep evals α =
      some (Array.ofFn (n := half) fun i => foldPair α evals[2 * i.val]! evals[2 * i.val + 1]!) := by
  unfold foldEvalStep
  have hcond : (evals.size == 0 || evals.size % 2 != 0) = false := by
    have h1 : (evals.size == 0) = false := beq_false_of_ne (by omega)
    have h2 : (evals.size % 2 != 0) = false := by rw [hsz]; simp
    rw [h1, h2]; rfl
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, show evals.size / 2 = half by omega]
  apply congrArg some
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  have hrg : List.range' [0:half].start [0:half].size [0:half].step = List.range' 0 half := by
    simp [Std.Legacy.Range.size]
  rw [hrg, Array.mkEmpty_eq]
  have hgen : ∀ (k : Nat) (hk : k ≤ half) (acc : Array GoldilocksExt5)
      (_hszA : acc.size = half - k),
      (∀ j (_hj : j < half - k), acc[j]'(by omega) = foldPair α evals[2 * j]! evals[2 * j + 1]!) →
      ((List.range' (half - k) k).foldl
        (fun out i => out.push (foldPair α evals[2 * i]! evals[2 * i + 1]!)) acc) =
      Array.ofFn (n := half) fun i => foldPair α evals[2 * i.val]! evals[2 * i.val + 1]! := by
    intro k; induction k with
    | zero =>
      intro _ acc hszA hgetA
      apply Array.ext
      · simp [hszA]
      · intro i hi1 hi2
        simp only [Array.getElem_ofFn]; simp only [Array.size_ofFn] at hi2; exact hgetA i (by omega)
    | succ r ih =>
      intro hle acc hszA hgetA
      rw [List.range'_succ, List.foldl_cons, show half - (r + 1) + 1 = half - r by omega]
      refine ih (by omega) _ (by simp [hszA]; omega) (fun j hj => ?_)
      by_cases hlt : j < acc.size
      · rw [Array.getElem_push_lt hlt]; exact hgetA j (by omega)
      · have hjEq : j = half - (r + 1) := by omega
        subst hjEq
        simp only [Array.getElem_push, show ¬(half - (r + 1) < acc.size) by omega, ↓reduceDIte]
  simp only [pure_bind, Id.run_pure]
  simpa only [Nat.sub_self] using hgen half (le_refl _) #[] (by simp) (fun _ hj => by omega)

/-- Iterative multilinear fold step matching `mle_outer`/`mle_inner`. -/
def mleFoldStepArr (cur : Array GoldilocksExt5) (α : GoldilocksExt5) : Array GoldilocksExt5 :=
  Array.ofFn (n := cur.size / 2) fun i => foldPair α cur[2 * i.val]! cur[2 * i.val + 1]!

theorem mleFoldStepArr_size (cur : Array GoldilocksExt5) (α : GoldilocksExt5) :
    (mleFoldStepArr cur α).size = cur.size / 2 := by
  simp [mleFoldStepArr]

/-- `mleEval evals tail = some res` when `evals.size = 2 ^ tail.size`, computed by `List.foldl` of `mleFoldStepArr`. -/
theorem mleEval_eq_foldl (evals tail : Array GoldilocksExt5) (hsz : evals.size = 2 ^ tail.size) :
    mleEval evals tail = some ((tail.toList.foldl mleFoldStepArr evals)[0]!) := by
  unfold mleEval foldEvals
  have hne : (evals.size != 2 ^ tail.size) = false := by simp [hsz]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.forIn_toList]
  have hgen : ∀ (xs : List GoldilocksExt5) (cur : Array GoldilocksExt5),
      cur.size = 2 ^ xs.length →
      (forIn (m := Option) xs cur fun α c =>
        match foldEvalStep c α with
        | some next => pure (ForInStep.yield next)
        | none => do
            failure
            pure (ForInStep.yield c)) = some (xs.foldl mleFoldStepArr cur) ∧
      (xs.foldl mleFoldStepArr cur).size = 1 := by
    intro xs; induction xs with
    | nil =>
      intro cur hszC; simp only [List.length_nil, Nat.pow_zero] at hszC
      exact ⟨rfl, hszC⟩
    | cons α rest ih =>
      intro cur hszC
      simp only [List.length_cons, Nat.pow_succ'] at hszC
      have hh : 0 < 2 ^ rest.length := Nat.two_pow_pos _
      rw [List.forIn_cons, foldEvalStep_eq cur (2 ^ rest.length) α hh hszC]
      have hnxtEq : (Array.ofFn (n := 2 ^ rest.length) fun i => foldPair α cur[2 * i.val]! cur[2 * i.val + 1]!) =
          mleFoldStepArr cur α := by
        unfold mleFoldStepArr; rw [show cur.size / 2 = 2 ^ rest.length by omega]
      rw [hnxtEq]; simp only [option_pure_bind, List.foldl_cons]
      exact ih (mleFoldStepArr cur α) (by rw [mleFoldStepArr_size]; omega)
  obtain ⟨hfor, hsz1⟩ := hgen tail.toList evals (by rwa [Array.length_toList])
  trans (some (tail.toList.foldl mleFoldStepArr evals) >>= fun __s => if (__s.size == 1) = true then some __s[0]! else none)
  · exact congrArg (· >>= _) hfor
  · rw [option_bind_some]; simp only [hsz1, beq_self_eq_true, ↓reduceIte]

/-! ## 2. `Phase3gSlices` & `peel_phase3g` -/

/-- Decomposed instruction slices of `emitPhase3g` (132 instructions at `pcs.phase3g`). -/
structure Phase3gSlices (table : Array PhaseEntry) (sp : ScheduleParams) (pcs : SubPc) : Prop where
  hHead   : PhaseSlice table pcs.phase3g (seqEmit pcs.phase3g [
              iLoadA0 H4MemLayout.rCur, iBrEq (sp.numRounds - 1) (pcs.phase3g + 39),
              iCall H4MemLayout.raL0 pcs.chSampExt5, iLoadE H4MemLayout.ret0,
              iStoreE H4MemLayout.combRand, iStoreE H4MemLayout.crPow,
              iLoadA0 H4MemLayout.rCurFs, iStoreA0 H4MemLayout.arg0,
              iCall H4MemLayout.raL0 pcs.glueOod,
              iStoreImm H4MemLayout.i0 0,
              iLoadE H4MemLayout.rCurQ, iSubMem H4MemLayout.i0,
              iOp opChGetE0 0 0 0, iBrEq 0 (pcs.phase3g + 35) ])
  hGlC    : PhaseSlice table (pcs.phase3g + 14) (seqEmit (pcs.phase3g + 14)
              (iStoreIdxFrom H4MemLayout.gluedCoeff H4MemLayout.gluedCnt H4MemLayout.crPow))
  hGlLdY  : PhaseSlice table (pcs.phase3g + 17) (seqEmit (pcs.phase3g + 17)
              [ iLoadA0 H4MemLayout.i0, iOp opMLoadE sp.L.roundYs 1 0 ])
  hGlStY  : PhaseSlice table (pcs.phase3g + 19) (seqEmit (pcs.phase3g + 19)
              (iStoreIdxE H4MemLayout.gluedY H4MemLayout.gluedCnt))
  hGlStS  : PhaseSlice table (pcs.phase3g + 21) (seqEmit (pcs.phase3g + 21)
              (iStoreIdxFrom H4MemLayout.gluedStart H4MemLayout.gluedCnt H4MemLayout.rCurFs))
  hGlUpd  : PhaseSlice table (pcs.phase3g + 24) (seqEmit (pcs.phase3g + 24) [
              iOp opChStoreA0 H4MemLayout.gluedCnt 0 1,
              iLoadA0 H4MemLayout.i0, iOp opMLoadE sp.L.roundFvs 1 0,
              iMulMem H4MemLayout.crPow, iAddMem H4MemLayout.claim, iStoreE H4MemLayout.claim,
              iLoadE H4MemLayout.crPow, iMulMem H4MemLayout.combRand, iStoreE H4MemLayout.crPow ])
  hGlInc  : PhaseSlice table (pcs.phase3g + 33) (seqEmit (pcs.phase3g + 33)
              (iIncMemTo H4MemLayout.i0 (pcs.phase3g + 10)))
  hFh     : PhaseSlice table (pcs.phase3g + 35) (seqEmit (pcs.phase3g + 35) [
              iStoreImm H4MemLayout.arg0 H4MemLayout.nextRootW, iStoreImm H4MemLayout.arg1 H4MemLayout.curRootW,
              iCall H4MemLayout.raL0 pcs.copyW8, iJmp (pcs.phase3g + 56),
              iStoreImm H4MemLayout.i0 0,
              iLoadE H4MemLayout.rCurQ, iSubMem H4MemLayout.i0, iOp opChGetE0 0 0 0, iBrEq 0 (pcs.phase3g + 56),
              iLoadA0 H4MemLayout.i0, iOp opMLoadY sp.L.roundYs 1 0,
              iLoadE H4MemLayout.constZero, iSetA0 (sp.resLen - 1), iOp opChMovJ 0 0 0,
              iOp opMHorner H4MemLayout.residual 0 0, iStoreE H4MemLayout.t0,
              iLoadA0 H4MemLayout.i0, iOp opMLoadE sp.L.roundFvs 1 0, iSubMem H4MemLayout.t0,
              iOp opMrkAssertE0 0 0 0, iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase3g + 40) ])
  hRNext  : PhaseSlice table (pcs.phase3g + 56) (seqEmit (pcs.phase3g + 56)
              (iIncMemTo H4MemLayout.rCur (pcs.phase3b + 1)))
  hTailI0 : PhaseSlice table (pcs.phase3g + 58) (seqEmit (pcs.phase3g + 58)
              [ iStoreImm H4MemLayout.i0 0 ])
  hTailSc : PhaseSlice table (pcs.phase3g + 59) (seqEmit (pcs.phase3g + 59) (
              [ iLoadA0 H4MemLayout.i0, iBrEq sp.fln (pcs.phase3g + 69),
                iStoreImm H4MemLayout.arg0 2, iCall H4MemLayout.raL0 pcs.whirScRnd ] ++
              iStoreIdxFrom H4MemLayout.allAlphas H4MemLayout.allAlphasLen H4MemLayout.ret0 ++
              [ iOp opChStoreA0 H4MemLayout.allAlphasLen 0 1 ] ++
              iIncMemTo H4MemLayout.i0 (pcs.phase3g + 59)))
  hTwMle  : PhaseSlice table (pcs.phase3g + 69) (seqEmit (pcs.phase3g + 69) [
              iStoreImm H4MemLayout.arg0 H4MemLayout.zWhir, iStoreImm H4MemLayout.arg1 H4MemLayout.allAlphas,
              iStoreImm H4MemLayout.arg2 sp.mIn, iCall H4MemLayout.raL0 pcs.eqEval,
              iLoadE H4MemLayout.ret0, iStoreE H4MemLayout.twAcc, iStoreImm H4MemLayout.i0 0,
              iLoadE H4MemLayout.gluedCnt, iSubMem H4MemLayout.i0, iOp opChGetE0 0 0 0, iBrEq 0 (pcs.phase3g + 98),
              iLoadE H4MemLayout.constOne, iStoreE H4MemLayout.pwAcc,
              iLoadA0 H4MemLayout.i0, iOp opMLoadY H4MemLayout.gluedY 1 0, iOp opMLoadA0 H4MemLayout.gluedStart 1 0,
              iOp opChMovJ 0 0 0,
              iOp opMPwTerm H4MemLayout.allAlphas 0 0, iMulMem H4MemLayout.pwAcc, iStoreE H4MemLayout.pwAcc,
              iOp opMYSq 0 0 0, iOp opMRegLin regJ 1 0, iBrEqElse sp.mIn (pcs.phase3g + 92) (pcs.phase3g + 86),
              iLoadA0 H4MemLayout.i0, iOp opMLoadE H4MemLayout.gluedCoeff 1 0, iMulMem H4MemLayout.pwAcc,
              iAddMem H4MemLayout.twAcc, iStoreE H4MemLayout.twAcc, iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase3g + 76),
              iStoreImm H4MemLayout.i1 0, iStoreImm H4MemLayout.i2 (2 ^ (sp.fln - 1)),
              iLoadA0 H4MemLayout.i1, iBrEq sp.fln (pcs.phase3g + 126),
              iOp opMLoadY (H4MemLayout.allAlphas + sp.tailStart) 1 0, iSetA0 0, iOp opChMovIdx 0 0 0,
              iLoadA0 H4MemLayout.i2, iOp opMRegLin regIdx pNeg1 0, iBrEq 0 (pcs.phase3g + 119) ])
  hMleC1  : PhaseSlice table (pcs.phase3g + 108) (seqEmit (pcs.phase3g + 108) (iCopyReg regIdx))
  hMleB   : PhaseSlice table (pcs.phase3g + 110) (seqEmit (pcs.phase3g + 110) [
              iOp opMRegLin regIdx 1 0, iOp opMLoadE H4MemLayout.residual 1 0, iAddA0 1,
              iOp opMFoldPair H4MemLayout.residual 0 0 ])
  hMleC2  : PhaseSlice table (pcs.phase3g + 114) (seqEmit (pcs.phase3g + 114) (iCopyReg regIdx))
  hMleSt  : PhaseSlice table (pcs.phase3g + 116) (seqEmit (pcs.phase3g + 116) [
              iOp opMStoreE H4MemLayout.residual 1 0, iAddA0 1,
              iOpTo opChMovIdx 0 0 0 (pcs.phase3g + 105),
              iLoadA0 H4MemLayout.i2, iOp opChSplitU64 splitModeBit 0 0 ])
  hMleC3  : PhaseSlice table (pcs.phase3g + 121) (seqEmit (pcs.phase3g + 121) (iCopyReg regA1))
  hMleI2  : PhaseSlice table (pcs.phase3g + 123) (seqEmit (pcs.phase3g + 123) [ iStoreA0 H4MemLayout.i2 ])
  hMleNxt : PhaseSlice table (pcs.phase3g + 124) (seqEmit (pcs.phase3g + 124)
              (iIncMemTo H4MemLayout.i1 (pcs.phase3g + 100)))
  hAccept : PhaseSlice table (pcs.phase3g + 126) (seqEmit (pcs.phase3g + 126) [
              iLoadE H4MemLayout.twAcc, iMulMem H4MemLayout.residual, iSubMem H4MemLayout.claim,
              iOp opMrkAssertE0 0 0 0, iSetA0 1, iOp opFsmHaltAccept 0 0 0 ])

theorem peel_phase3g {table : Array PhaseEntry} {sp : ScheduleParams} {pcs : SubPc}
    (h : PhaseSlice table pcs.phase3g (emitPhase3g sp pcs)) :
    Phase3gSlices table sp pcs := by
  unfold emitPhase3g at h; dsimp only at h
  obtain ⟨h19, hAccept⟩ := phaseSlice_seqEmit_split h
  obtain ⟨h18, hMleNxt⟩ := phaseSlice_seqEmit_split h19
  obtain ⟨h17, hMleI2⟩  := phaseSlice_seqEmit_split h18
  obtain ⟨h16, hMleC3⟩  := phaseSlice_seqEmit_split h17
  obtain ⟨h15, hMleSt⟩  := phaseSlice_seqEmit_split h16
  obtain ⟨h14, hMleC2⟩  := phaseSlice_seqEmit_split h15
  obtain ⟨h13, hMleB⟩   := phaseSlice_seqEmit_split h14
  obtain ⟨h12, hMleC1⟩  := phaseSlice_seqEmit_split h13
  obtain ⟨h11, hTwMle⟩  := phaseSlice_seqEmit_split h12
  -- Group `b+58..68` cleanly so we extract `hTailI0` and `hTailSc`:
  obtain ⟨h10, hScInc⟩  := phaseSlice_seqEmit_split h11
  obtain ⟨h9,  hScUpd⟩  := phaseSlice_seqEmit_split h10
  obtain ⟨h8,  hScSt⟩   := phaseSlice_seqEmit_split h9
  obtain ⟨h7,  hTailHd⟩ := phaseSlice_seqEmit_split h8
  obtain ⟨h6,  hRNext⟩  := phaseSlice_seqEmit_split h7
  obtain ⟨h5,  hFh⟩     := phaseSlice_seqEmit_split h6
  obtain ⟨h4,  hGlInc⟩  := phaseSlice_seqEmit_split h5
  obtain ⟨h3,  hGlUpd⟩  := phaseSlice_seqEmit_split h4
  obtain ⟨h2,  hGlStS⟩  := phaseSlice_seqEmit_split h3
  obtain ⟨h1,  hGlStY⟩  := phaseSlice_seqEmit_split h2
  obtain ⟨h0,  hGlLdY⟩  := phaseSlice_seqEmit_split h1
  obtain ⟨hHead, hGlC⟩  := phaseSlice_seqEmit_split h0
  have hStoreIdxE_len : ∀ b i, (iStoreIdxE b i).length = 2 := fun _ _ => rfl
  have hCopyReg_len : ∀ r, (iCopyReg r).length = 2 := fun _ => rfl
  simp only [List.length_append, List.length_cons, List.length_nil, iStoreIdxFrom_len,
    hStoreIdxE_len, iIncMemTo_len, hCopyReg_len, Nat.reduceAdd] at hGlC hGlLdY hGlStY hGlStS hGlUpd hGlInc hFh hRNext hTailHd hScSt hScUpd hScInc hTwMle hMleC1 hMleB hMleC2 hMleSt hMleC3 hMleI2 hMleNxt hAccept
  -- Split `hTailHd` (at `b + 58`, 5 instrs) into `hTailI0` (1 instr) + `hSc0` (4 instrs):
  have hTailHd' : PhaseSlice table (pcs.phase3g + 58) (seqEmit (pcs.phase3g + 58)
      ([ iStoreImm H4MemLayout.i0 0 ] ++
       [ iLoadA0 H4MemLayout.i0, iBrEq sp.fln (pcs.phase3g + 69),
         iStoreImm H4MemLayout.arg0 2, iCall H4MemLayout.raL0 pcs.whirScRnd ])) := hTailHd
  obtain ⟨hTailI0, hSc0⟩ := phaseSlice_seqEmit_split hTailHd'
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at hSc0
  -- Recombine `hSc0 ++ hScSt ++ hScUpd ++ hScInc` into `hTailSc` at `b + 59`:
  have phaseSlice_app : ∀ {b : Nat} {xs ys : List PhaseEntry},
      PhaseSlice table b xs → PhaseSlice table (b + xs.length) ys → PhaseSlice table b (xs ++ ys) := by
    intro b xs ys hx hy i hi
    by_cases hlt : i < xs.length
    · rw [List.getElem_append_left hlt]; exact hx i hlt
    · rw [List.getElem_append_right (by omega)]
      have hi' : i - xs.length < ys.length := by rw [List.length_append] at hi; omega
      simpa only [show b + xs.length + (i - xs.length) = b + i by omega] using hy (i - xs.length) hi'
  have hTailSc : PhaseSlice table (pcs.phase3g + 59) (seqEmit (pcs.phase3g + 59) (
      [ iLoadA0 H4MemLayout.i0, iBrEq sp.fln (pcs.phase3g + 69),
        iStoreImm H4MemLayout.arg0 2, iCall H4MemLayout.raL0 pcs.whirScRnd ] ++
      iStoreIdxFrom H4MemLayout.allAlphas H4MemLayout.allAlphasLen H4MemLayout.ret0 ++
      [ iOp opChStoreA0 H4MemLayout.allAlphasLen 0 1 ] ++
      iIncMemTo H4MemLayout.i0 (pcs.phase3g + 59))) := by
    have hA : PhaseSlice table (pcs.phase3g + 59) (seqEmit (pcs.phase3g + 59)
        ([ iLoadA0 H4MemLayout.i0, iBrEq sp.fln (pcs.phase3g + 69),
           iStoreImm H4MemLayout.arg0 2, iCall H4MemLayout.raL0 pcs.whirScRnd ] ++
         iStoreIdxFrom H4MemLayout.allAlphas H4MemLayout.allAlphasLen H4MemLayout.ret0)) := by
      rw [seqEmit_append]; exact phaseSlice_app hSc0 (by simpa [seqEmit_length, Nat.add_assoc] using hScSt)
    have hB : PhaseSlice table (pcs.phase3g + 59) (seqEmit (pcs.phase3g + 59)
        (([ iLoadA0 H4MemLayout.i0, iBrEq sp.fln (pcs.phase3g + 69),
            iStoreImm H4MemLayout.arg0 2, iCall H4MemLayout.raL0 pcs.whirScRnd ] ++
          iStoreIdxFrom H4MemLayout.allAlphas H4MemLayout.allAlphasLen H4MemLayout.ret0) ++
         [ iOp opChStoreA0 H4MemLayout.allAlphasLen 0 1 ])) := by
      rw [seqEmit_append]
      exact phaseSlice_app hA (by simpa [seqEmit_length, List.length_append, iStoreIdxFrom_len, Nat.add_assoc] using hScUpd)
    rw [seqEmit_append]
    exact phaseSlice_app hB (by simpa [seqEmit_length, List.length_append, iStoreIdxFrom_len, Nat.add_assoc] using hScInc)
  exact ⟨hHead, hGlC, hGlLdY, hGlStY, hGlStS, hGlUpd, hGlInc, hFh, hRNext, hTailI0, hTailSc,
    hTwMle, hMleC1, hMleB, hMleC2, hMleSt, hMleC3, hMleI2, hMleNxt, hAccept⟩

/-! ## 3. Phase 3g Round Tail (`phase3g_round_spec`: Non-Final Glue & Final Horner) -/

section Phase3gFsm

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- Non-final `whir_gl_loop` (`b + 10 → b + 35`): glues `qCount` folded queries at `foldStart`
with powers `cr0, cr0 * shiftRand, ...`, updating `gluedCnt`, `gluedCoeff/Y/Start`, `claim`, `crPow`. -/
private theorem phase3g_glLoop {sp : ScheduleParams} {pcs : SubPc} {qCount foldStart cnt0 fuel : Nat}
    {shiftRand cr0 cl0 : GoldilocksExt5} {glued0 : Array GluedClaim}
    {foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5)} {s : FsmState}
    (h3g : Phase3gSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hndLt : sp.L.nodes + 4096 < Goldilocks.order)
    (hqLe : qCount ≤ sp.L.maxQueries) (hglSz : glued0.size = cnt0)
    (hcntLe : cnt0 + qCount ≤ H4MemLayout.maxGlued) (hfqSz : foldedQueries.size = qCount)
    (hst : s.st = pcs.phase3g + 10)
    (hrQ : s.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount))
    (hrFs : s.mem H4MemLayout.rCurFs = GoldilocksExt5.embed (Goldilocks.ofNat foldStart))
    (hi0 : (s.mem H4MemLayout.i0).c0 = Goldilocks.ofNat 0)
    (hcomb : s.mem H4MemLayout.combRand = shiftRand)
    (hcr : s.mem H4MemLayout.crPow = cr0)
    (hcl : s.mem H4MemLayout.claim = cl0)
    (hgl : GluedMem s.mem glued0)
    (hry : ∀ i (hi : i < qCount), s.mem (sp.L.roundYs + i) = (foldedQueries[i]'(by omega)).1)
    (hrf : ∀ i (hi : i < qCount), s.mem (sp.L.roundFvs + i) = (foldedQueries[i]'(by omega)).2)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let qClaims : Array GluedClaim := Array.ofFn (n := qCount) fun i =>
      { foldStart := foldStart, scalar := cr0.mul (powExt5 shiftRand i.val),
        point := (foldedQueries[i.val]'(by omega)).1 }
    let clF : GoldilocksExt5 := (List.range' 0 qCount).foldl
      (fun a i => a.add ((cr0.mul (powExt5 shiftRand i)).mul (foldedQueries[i]!).2)) cl0
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3g + 35 ∧
      s'.mem H4MemLayout.claim = clF ∧
      GluedMem s'.mem (glued0 ++ qClaims) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.gluedCnt ∧
        a ≠ H4MemLayout.claim ∧ a ≠ H4MemLayout.crPow ∧
        ¬(H4MemLayout.gluedCoeff ≤ a ∧ a < H4MemLayout.gluedStart + H4MemLayout.maxGlued)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have h3gLt : pcs.phase3g + 132 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hglStartEnd : H4MemLayout.gluedStart + H4MemLayout.maxGlued ≤ sp.L.roundYs := by
    unfold H4MemLayout.roundYs H4MemLayout.queries H4MemLayout.residual H4MemLayout.maxResidual
      H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
  have hryGe1804 : 1804 ≤ sp.L.roundYs := by
    unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at hglStartEnd; omega
  have hglY_in : ∀ k < H4MemLayout.maxGlued,
      H4MemLayout.gluedCoeff ≤ H4MemLayout.gluedY + k ∧
      H4MemLayout.gluedY + k < H4MemLayout.gluedStart + H4MemLayout.maxGlued := fun k hk => by
    unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega
  have hglC_in : ∀ k < H4MemLayout.maxGlued,
      H4MemLayout.gluedCoeff ≤ H4MemLayout.gluedCoeff + k ∧
      H4MemLayout.gluedCoeff + k < H4MemLayout.gluedStart + H4MemLayout.maxGlued := fun k hk => by
    unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega
  have hglS_in : ∀ k < H4MemLayout.maxGlued,
      H4MemLayout.gluedCoeff ≤ H4MemLayout.gluedStart + k ∧
      H4MemLayout.gluedStart + k < H4MemLayout.gluedStart + H4MemLayout.maxGlued := fun k hk => by
    unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega
  let keep : Nat → Prop := fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.gluedCnt ∧
    a ≠ H4MemLayout.claim ∧ a ≠ H4MemLayout.crPow ∧
    ¬(H4MemLayout.gluedCoeff ≤ a ∧ a < H4MemLayout.gluedStart + H4MemLayout.maxGlued)
  have hkeepLow : ∀ a, a < H4MemLayout.gluedCoeff → a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.gluedCnt →
      a ≠ H4MemLayout.claim → a ≠ H4MemLayout.crPow → keep a := fun a hlt h1 h2 h3 h4 =>
    ⟨h1, h2, h3, h4, by omega⟩
  have hkeepRy : ∀ i < qCount, keep (sp.L.roundYs + i) := fun i _ =>
    ⟨by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.gluedCnt; omega,
     by unfold H4MemLayout.claim; omega, by unfold H4MemLayout.crPow; omega, by omega⟩
  have hkeepRf : ∀ i < qCount, keep (sp.L.roundFvs + i) := fun i _ =>
    ⟨by unfold H4MemLayout.i0 H4MemLayout.roundFvs; omega, by unfold H4MemLayout.gluedCnt H4MemLayout.roundFvs; omega,
     by unfold H4MemLayout.claim H4MemLayout.roundFvs; omega, by unfold H4MemLayout.crPow H4MemLayout.roundFvs; omega,
     by unfold H4MemLayout.roundFvs; omega⟩
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ qCount) {fL : Nat} {sL : FsmState}
      {clL : GoldilocksExt5} {glAcc : Array GluedClaim},
      sL.st = pcs.phase3g + 10 →
      glAcc.size = cnt0 + (qCount - rem) →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (qCount - rem) →
      sL.mem H4MemLayout.claim = clL →
      sL.mem H4MemLayout.crPow = cr0.mul (powExt5 shiftRand (qCount - rem)) →
      GluedMem sL.mem glAcc →
      MemKept s.mem sL.mem keep →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ fF sF, fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3g + 35 ∧
        sF.mem H4MemLayout.claim = (List.range' (qCount - rem) rem).foldl
          (fun a i => a.add ((cr0.mul (powExt5 shiftRand i)).mul (foldedQueries[i]!).2)) clL ∧
        GluedMem sF.mem (glAcc ++ Array.ofFn (n := rem) fun j =>
          { foldStart := foldStart, scalar := cr0.mul (powExt5 shiftRand (qCount - rem + j.val)),
            point := (foldedQueries[qCount - rem + j.val]'(by omega)).1 }) ∧
        MemKept sL.mem sF.mem keep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL clL glAcc hstL _ hi0L hclL _ hglL hkpL hrL
      have hrQL : sL.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount) := by
        rw [hkpL _ (hkeepLow _ (by decide) (by decide) (by decide) (by decide) (by decide)), hrQ]
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3g.hHead, 10) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3g.hHead, 11) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3g.hHead, 12) hr2; dsimp only at hr3
      have hd0 : ((sL.mem H4MemLayout.rCurQ).sub (sL.mem H4MemLayout.i0)).c0 = Goldilocks.ofNat 0 := by
        unfold GoldilocksExt5.sub; dsimp only; rw [hrQL, hi0L, Nat.sub_zero]; exact gl_sub_self _
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at h3g.hHead, 13) (by omega) hd0 hr3; dsimp only at hr4
      obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
      exact ⟨f4, s4, by omega, by rw [hs4]; dsimp only; omega, by rw [hs4], by rw [hs4]; exact hclL,
        by rw [hs4]; simpa using hglL, fun _ _ => by rw [hs4], hr4⟩
    | succ r ih =>
      intro hrle fL sL clL glAcc hstL hglASz hi0L hclL hcrL hglL hkpL hrL
      set idx := qCount - (r + 1)
      set cIdx := cnt0 + idx
      have hqLtOrd : qCount < Goldilocks.order := by
        unfold H4MemLayout.maxGlued Goldilocks.order at *; omega
      have hi0N : (sL.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0L]; exact gl_toNat_ofNat_lt (by omega)
      have hcN : (sL.mem H4MemLayout.gluedCnt).c0.toNat = cIdx := by
        rw [hglL.2.1, hglASz]; exact gl_toNat_ofNat_lt (by unfold H4MemLayout.maxGlued Goldilocks.order at *; omega)
      have hrQL : sL.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount) := by
        rw [hkpL _ (hkeepLow _ (by decide) (by decide) (by decide) (by decide) (by decide)), hrQ]
      have hrFsL : sL.mem H4MemLayout.rCurFs = GoldilocksExt5.embed (Goldilocks.ofNat foldStart) := by
        rw [hkpL _ (hkeepLow _ (by decide) (by decide) (by decide) (by decide) (by decide)), hrFs]
      have hcombL : sL.mem H4MemLayout.combRand = shiftRand := by
        rw [hkpL _ (hkeepLow _ (by decide) (by decide) (by decide) (by decide) (by decide)), hcomb]
      have hryL : sL.mem (sp.L.roundYs + idx) = (foldedQueries[idx]'(by omega)).1 := by
        rw [hkpL _ (hkeepRy idx (by omega)), hry idx (by omega)]
      have hrfL : sL.mem (sp.L.roundFvs + idx) = (foldedQueries[idx]'(by omega)).2 := by
        rw [hkpL _ (hkeepRf idx (by omega)), hrf idx (by omega)]
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3g.hHead, 10) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3g.hHead, 11) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3g.hHead, 12) hr2; dsimp only at hr3
      have hdNe : ((sL.mem H4MemLayout.rCurQ).sub (sL.mem H4MemLayout.i0)).c0 ≠ Goldilocks.ofNat 0 := by
        unfold GoldilocksExt5.sub; dsimp only; rw [hrQL, hi0L]
        exact gl_sub_ofNat_ne_zero hqLtOrd (by omega) (by omega)
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at h3g.hHead, 13) (by omega) hdNe hr3
      -- `14..16`: `gluedCoeff[cIdx] := crPow`
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at h3g.hGlC, 0) (gl_lt_order_of_le_65536 (by decide)) hr4
      obtain ⟨_, f6, hf6, hr6⟩ := elim_loadE_abs (by ps_at h3g.hGlC, 1) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_storeE_idx (by ps_at h3g.hGlC, 2)
        (by dsimp only; rw [hcN]; unfold H4MemLayout.gluedCoeff H4MemLayout.maxGlued Goldilocks.order at *; omega) hr6; dsimp only at hr7
      -- `17..20`: `gluedY[cIdx] := roundYs[idx]`
      obtain ⟨_, f8, hf8, hr8⟩ := elim_loadA0_abs (by ps_at h3g.hGlLdY, 0) (gl_lt_order_of_le_65536 (by decide)) hr7; dsimp only at hr8
      obtain ⟨_, f9, hf9, hr9⟩ := elim_loadE_idx (by ps_at h3g.hGlLdY, 1)
        (by dsimp only; rw [mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gluedCoeff; omega), hi0N]
            unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs at hndLt; omega) hr8
      dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_loadA0_abs (by ps_at h3g.hGlStY, 0) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeE_idx (by ps_at h3g.hGlStY, 1)
        (by dsimp only; rw [mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedCoeff; omega), hcN]
            unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued Goldilocks.order at *; omega) hr10; dsimp only at hr11
      -- `21..23`: `gluedStart[cIdx] := rCurFs`
      obtain ⟨_, f12, hf12, hr12⟩ := elim_loadA0_abs (by ps_at h3g.hGlStS, 0) (gl_lt_order_of_le_65536 (by decide)) hr11; dsimp only at hr12
      obtain ⟨_, f13, hf13, hr13⟩ := elim_loadE_abs (by ps_at h3g.hGlStS, 1) (gl_lt_order_of_le_65536 (by decide)) hr12; dsimp only at hr13
      obtain ⟨_, f14, hf14, hr14⟩ := elim_storeE_idx (by ps_at h3g.hGlStS, 2)
        (by dsimp only; rw [mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega),
            mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedCoeff; omega), hcN]
            unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued Goldilocks.order at *; omega) hr13
      dsimp only at hr14
      -- `24..34`: `gluedCnt += 1; claim += roundFvs[idx]*crPow; crPow *= combRand; i0 += 1; jmp b+10`
      obtain ⟨_, f15, hf15, hr15⟩ := elim_storeA0_abs (by ps_at h3g.hGlUpd, 0) (gl_lt_order_of_le_65536 (by decide)) hr14; dsimp only at hr15
      obtain ⟨_, f16, hf16, hr16⟩ := elim_loadA0_abs (by ps_at h3g.hGlUpd, 1) (gl_lt_order_of_le_65536 (by decide)) hr15; dsimp only at hr16
      obtain ⟨s16, hs16, hr16⟩ : ∃ s16, s16 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f16 s16 = some true := ⟨_, rfl, hr16⟩
      have hc1 : (memWrite sL.mem (H4MemLayout.gluedCoeff + (sL.mem H4MemLayout.gluedCnt).c0.toNat) (sL.mem H4MemLayout.crPow) H4MemLayout.gluedCnt).c0.toNat = cIdx := by
        rw [mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedCoeff; omega), hcN]
      have hc2 : (memWrite (memWrite sL.mem (H4MemLayout.gluedCoeff + (sL.mem H4MemLayout.gluedCnt).c0.toNat) (sL.mem H4MemLayout.crPow))
          (H4MemLayout.gluedY + (memWrite sL.mem (H4MemLayout.gluedCoeff + (sL.mem H4MemLayout.gluedCnt).c0.toNat) (sL.mem H4MemLayout.crPow) H4MemLayout.gluedCnt).c0.toNat)
          (memWrite sL.mem (H4MemLayout.gluedCoeff + (sL.mem H4MemLayout.gluedCnt).c0.toNat) (sL.mem H4MemLayout.crPow) (sp.L.roundYs + (memWrite sL.mem (H4MemLayout.gluedCoeff + (sL.mem H4MemLayout.gluedCnt).c0.toNat) (sL.mem H4MemLayout.crPow) H4MemLayout.i0).c0.toNat)) H4MemLayout.gluedCnt).c0.toNat = cIdx := by
        rw [mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega), hc1]
      have hs16_notGl : ∀ a, a ≠ H4MemLayout.gluedCnt →
          ¬(H4MemLayout.gluedCoeff ≤ a ∧ a < H4MemLayout.gluedStart + H4MemLayout.maxGlued) →
          s16.mem a = sL.mem a := fun a hcnt hnot => by
        rw [hs16]; dsimp only
        rw [mw_ne hcnt,
          mw_ne (by intro h; apply hnot; rw [h, hc2]; exact hglS_in cIdx (by omega)),
          mw_ne (by intro h; apply hnot; rw [h, hc1]; exact hglY_in cIdx (by omega)),
          mw_ne (by intro h; apply hnot; rw [h, hcN]; exact hglC_in cIdx (by omega))]
      have hs16_a0 : s16.a0.toNat = idx := by
        have hi0_16 := hs16_notGl H4MemLayout.i0 (by decide) (by unfold H4MemLayout.i0 H4MemLayout.gluedCoeff; omega)
        rw [hs16] at hi0_16 ⊢; dsimp only at hi0_16 ⊢; rw [hi0_16, hi0N]
      obtain ⟨_, f17, hf17, hr17⟩ := elim_loadE_idx (by rw [hs16]; ps_at h3g.hGlUpd, 2)
        (by rw [hs16_a0]; unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag at hndLt; omega) hr16
      obtain ⟨_, f18, hf18, hr18⟩ := elim_mulMem_abs (by ps_at h3g.hGlUpd, 3) (gl_lt_order_of_le_65536 (by decide)) hr17; dsimp only at hr18
      obtain ⟨_, f19, hf19, hr19⟩ := elim_addMem_abs (by ps_at h3g.hGlUpd, 4) (gl_lt_order_of_le_65536 (by decide)) hr18; dsimp only at hr19
      obtain ⟨_, f20, hf20, hr20⟩ := elim_storeE_abs (by ps_at h3g.hGlUpd, 5) (gl_lt_order_of_le_65536 (by decide)) hr19; dsimp only at hr20
      obtain ⟨_, f21, hf21, hr21⟩ := elim_loadE_abs (by ps_at h3g.hGlUpd, 6) (gl_lt_order_of_le_65536 (by decide)) hr20; dsimp only at hr21
      obtain ⟨_, f22, hf22, hr22⟩ := elim_mulMem_abs (by ps_at h3g.hGlUpd, 7) (gl_lt_order_of_le_65536 (by decide)) hr21; dsimp only at hr22
      obtain ⟨_, f23, hf23, hr23⟩ := elim_storeE_abs (by ps_at h3g.hGlUpd, 8) (gl_lt_order_of_le_65536 (by decide)) hr22; dsimp only at hr23
      obtain ⟨_, f24, hf24, hr24⟩ := elim_incMem (by ps_at h3g.hGlInc, 0) (by ps_at h3g.hGlInc, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr23; dsimp only at hr24
      obtain ⟨sN, hsN, hr24⟩ : ∃ sN, sN = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f24 sN = some true := ⟨_, rfl, hr24⟩
      have hsN_16 : ∀ a, a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.crPow → a ≠ H4MemLayout.claim →
          sN.mem a = s16.mem a := fun a h1 h2 h3 => by
        rw [hsN]; dsimp only; rw [mw_ne h1, mw_ne h2, mw_ne h3]
      have hkeepN : MemKept sL.mem sN.mem keep := fun a ha => by
        rw [hsN_16 a ha.1 ha.2.2.2.1 ha.2.2.1, hs16_notGl a ha.2.1 ha.2.2.2.2]
      set newClaim : GluedClaim := GluedClaim.mk foldStart (cr0.mul (powExt5 shiftRand idx)) (foldedQueries[idx]'(by omega)).1
      have hclN : sN.mem H4MemLayout.claim =
          clL.add ((cr0.mul (powExt5 shiftRand idx)).mul (foldedQueries[idx]!).2) := by
        rw [hsN]; dsimp only
        rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hs16_a0,
          hs16_notGl (sp.L.roundFvs + idx) (by unfold H4MemLayout.roundFvs H4MemLayout.gluedCnt; omega)
            (by unfold H4MemLayout.roundFvs; omega),
          hs16_notGl H4MemLayout.crPow (by decide) (by unfold H4MemLayout.crPow H4MemLayout.gluedCoeff; omega),
          hs16_notGl H4MemLayout.claim (by decide) (by unfold H4MemLayout.claim H4MemLayout.gluedCoeff; omega),
          hclL, hcrL, hrfL, getElem!_pos foldedQueries idx (by omega)]
        apply toModel_injective; simp only [ext5_toModel_add, ext5_toModel_mul]; ring
      have hcrN : sN.mem H4MemLayout.crPow = cr0.mul (powExt5 shiftRand (qCount - r)) := by
        rw [hsN]; dsimp only
        rw [mw_ne (by decide), mw_eq, mw_ne (by decide), mw_ne (by decide),
          hs16_notGl H4MemLayout.combRand (by decide) (by unfold H4MemLayout.combRand H4MemLayout.gluedCoeff; omega),
          hs16_notGl H4MemLayout.crPow (by decide) (by unfold H4MemLayout.crPow H4MemLayout.gluedCoeff; omega),
          hcombL, hcrL, show qCount - r = idx + 1 by omega]
        rw [show powExt5 shiftRand (idx + 1) = (powExt5 shiftRand idx).mul shiftRand from rfl]
        apply toModel_injective; simp only [ext5_toModel_mul]; ring
      have hglN : GluedMem sN.mem (glAcc.push newClaim) := by
        refine ⟨by simp [hglASz]; omega, ?_, fun k hk => ?_⟩
        · rw [hsN_16 H4MemLayout.gluedCnt (by decide) (by decide) (by decide), hs16]; dsimp only
          rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega),
            mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedCoeff; omega), hglL.2.1,
            gl_ofNat_add, Array.size_push]
        · by_cases hlt : k < glAcc.size
          · rw [Array.getElem_push_lt hlt]
            have hkp := hglL.2.2 k hlt
            refine ⟨?_, ?_, ?_⟩
            · rw [hsN_16 _ (by unfold H4MemLayout.i0 H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.crPow H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.claim H4MemLayout.gluedCoeff; omega), hs16]; dsimp only
              rw [mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedCoeff; omega),
                mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega),
                mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega),
                mw_ne (by rw [hcN]; omega), hkp.1]
            · rw [hsN_16 _ (by unfold H4MemLayout.i0 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.crPow H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.claim H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega), hs16]; dsimp only
              rw [mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega),
                mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega),
                mw_ne (by rw [hc1]; omega),
                mw_ne (by rw [hcN]; unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega), hkp.2.1]
            · rw [hsN_16 _ (by unfold H4MemLayout.i0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.crPow H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.claim H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega), hs16]; dsimp only
              rw [mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega),
                mw_ne (by rw [hc2]; omega),
                mw_ne (by rw [hc1]; unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega),
                mw_ne (by rw [hcN]; unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega), hkp.2.2]
          · have hkEq : k = cIdx := by simp only [Array.size_push] at hk; omega
            subst hkEq
            simp only [Array.getElem_push, show ¬(cIdx < glAcc.size) by omega, ↓reduceDIte]
            refine ⟨?_, ?_, ?_⟩
            · rw [hsN_16 _ (by unfold H4MemLayout.i0 H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.crPow H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.claim H4MemLayout.gluedCoeff; omega), hs16]; dsimp only
              rw [mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedCoeff; omega),
                mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega),
                mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega),
                hcN, mw_eq, hcrL]
            · rw [hsN_16 _ (by unfold H4MemLayout.i0 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.crPow H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.claim H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega), hs16]; dsimp only
              rw [mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega),
                mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega),
                hc1, mw_eq,
                mw_ne (by rw [hcN]; unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega),
                mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gluedCoeff; omega), hi0N, hryL]
            · rw [hsN_16 _ (by unfold H4MemLayout.i0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.crPow H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
                (by unfold H4MemLayout.claim H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega), hs16]; dsimp only
              rw [mw_ne (by unfold H4MemLayout.gluedCnt H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega),
                hc2, mw_eq,
                mw_ne (by unfold H4MemLayout.rCurFs H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega),
                mw_ne (by unfold H4MemLayout.rCurFs H4MemLayout.gluedCoeff; omega), hrFsL]
      have hi0N' : (sN.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (qCount - r) := by
        rw [hsN]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
        rw [mw_ne (by decide), mw_ne (by decide),
          hs16_notGl H4MemLayout.i0 (by decide) (by unfold H4MemLayout.i0 H4MemLayout.gluedCoeff; omega),
          hi0L, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, show idx + 1 = qCount - r by omega]
      obtain ⟨fF, sF, hfF, hstepF, hstF, hclF, hglF, hkpF, hrF⟩ :=
        ih (by omega) (by rw [hsN]) (by simp [hglASz]; omega) hi0N' hclN hcrN hglN
          (fun a ha => by rw [hkeepN a ha, hkpL a ha]) hr24
      have hArrEq : glAcc.push newClaim ++
          Array.ofFn (n := r) (fun j => GluedClaim.mk foldStart (cr0.mul (powExt5 shiftRand (qCount - r + j.val)))
            (foldedQueries[qCount - r + j.val]'(by omega)).1) =
          glAcc ++ Array.ofFn (n := r + 1) (fun j => GluedClaim.mk foldStart (cr0.mul (powExt5 shiftRand (idx + j.val)))
            (foldedQueries[idx + j.val]'(by omega)).1) := by
        apply Array.ext
        · simp; omega
        · intro k hk1 hk2
          by_cases h1 : k < glAcc.size
          · rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt h1,
              Array.getElem_append_left h1]
          · by_cases h2 : k = glAcc.size
            · subst h2
              rw [Array.getElem_append_left (by simp), Array.getElem_push,
                Array.getElem_append_right (le_refl _), Array.getElem_ofFn]
              simp only [show ¬(glAcc.size < glAcc.size) by omega, ↓reduceDIte, Nat.sub_self, Nat.add_zero, newClaim]
            · rw [Array.getElem_append_right (by simp; omega), Array.getElem_ofFn,
                Array.getElem_append_right (by omega), Array.getElem_ofFn]
              simp only [Array.size_push, show qCount - r + (k - (glAcc.size + 1)) = idx + (k - glAcc.size) by omega]
      refine ⟨fF, sF,
        by have h12 : f12 < fL := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12; omega
           clear * - h12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 hf23 hf24 hfF; omega,
        by rw [hsN] at hstepF; rw [hs16] at hstepF; dsimp only at hstepF; omega, hstF,
        by rw [List.range'_succ, List.foldl_cons, show idx + 1 = qCount - r by omega]; exact hclF,
        by rwa [← hArrEq], fun a ha => by rw [hkpF a ha, hkeepN a ha], hrF⟩
  obtain ⟨fF, sF, hfF, hstepF, hstF, hclF, hglF, hkpF, hrF⟩ :=
    hloop qCount (le_refl _) hst (by omega) (by simpa using hi0) hcl
      (by rw [Nat.sub_self, hcr]; apply toModel_injective; simp [powExt5, ext5_toModel_mul, ext5_toModel_one])
      hgl (fun _ _ => rfl) hrun
  exact ⟨fF, sF, hfF, hstepF, hstF, by simpa using hclF, by simpa using hglF, hkpF, hrF⟩

/-- Final-round `whir_fh_loop` (`b + 40 → b + 56`): asserts `roundFvs[i] = evalUnivariateHorner residual roundYs[i]`
for every `i < qCount`. -/
private theorem phase3g_fhLoop {sp : ScheduleParams} {pcs : SubPc} {qCount fuel : Nat}
    {residual : Array GoldilocksExt5} {foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5)}
    {s : FsmState}
    (h3g : Phase3gSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hndLt : sp.L.nodes + 4096 < Goldilocks.order)
    (hresLen : sp.resLen = residual.size) (hresPos : 0 < sp.resLen) (hresLe : sp.resLen ≤ H4MemLayout.maxResidual)
    (hqLe : qCount ≤ sp.L.maxQueries) (hfqSz : foldedQueries.size = qCount)
    (hst : s.st = pcs.phase3g + 40)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hrQ : s.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount))
    (hi0 : (s.mem H4MemLayout.i0).c0 = Goldilocks.ofNat 0)
    (hresM : MemHasExt5Array s.mem H4MemLayout.residual residual)
    (hry : ∀ i (hi : i < qCount), s.mem (sp.L.roundYs + i) = (foldedQueries[i]'(by omega)).1)
    (hrf : ∀ i (hi : i < qCount), s.mem (sp.L.roundFvs + i) = (foldedQueries[i]'(by omega)).2)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3g + 56 ∧
      (∀ i (hi : i < qCount),
        (foldedQueries[i]'(by omega)).2 = evalUnivariateHorner residual (foldedQueries[i]'(by omega)).1) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have h3gLt : pcs.phase3g + 132 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hry1804 : 1804 ≤ sp.L.roundYs := by
    unfold H4MemLayout.roundYs H4MemLayout.queries H4MemLayout.residual H4MemLayout.maxResidual
      H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ qCount) {fL : Nat} {sL : FsmState},
      sL.st = pcs.phase3g + 40 →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (qCount - rem) →
      MemKept s.mem sL.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ fF sF, fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3g + 56 ∧
        (∀ j (hj : j < rem),
          (foldedQueries[qCount - rem + j]'(by omega)).2 =
            evalUnivariateHorner residual (foldedQueries[qCount - rem + j]'(by omega)).1) ∧
        MemKept sL.mem sF.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0) ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL hstL hi0L hkpL hrL
      have hrQL : sL.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount) := by
        rw [hkpL _ ⟨by decide, by decide⟩, hrQ]
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3g.hFh, 5) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3g.hFh, 6) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3g.hFh, 7) hr2; dsimp only at hr3
      have hd0 : ((sL.mem H4MemLayout.rCurQ).sub (sL.mem H4MemLayout.i0)).c0 = Goldilocks.ofNat 0 := by
        unfold GoldilocksExt5.sub; dsimp only; rw [hrQL, hi0L, Nat.sub_zero]; exact gl_sub_self _
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at h3g.hFh, 8) (by omega) hd0 hr3; dsimp only at hr4
      obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
      exact ⟨f4, s4, by omega, by rw [hs4]; dsimp only; omega, by rw [hs4], fun _ hj => by omega,
        fun _ _ => by rw [hs4], hr4⟩
    | succ r ih =>
      intro hrle fL sL hstL hi0L hkpL hrL
      set idx := qCount - (r + 1)
      have hqLtOrd : qCount < Goldilocks.order := by
        unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs H4MemLayout.roundYs at hndLt; omega
      have hi0N : (sL.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0L]; exact gl_toNat_ofNat_lt (by omega)
      have hrQL : sL.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount) := by
        rw [hkpL _ ⟨by decide, by decide⟩, hrQ]
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3g.hFh, 5) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3g.hFh, 6) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3g.hFh, 7) hr2; dsimp only at hr3
      have hdNe : ((sL.mem H4MemLayout.rCurQ).sub (sL.mem H4MemLayout.i0)).c0 ≠ Goldilocks.ofNat 0 := by
        unfold GoldilocksExt5.sub; dsimp only; rw [hrQL, hi0L]
        exact gl_sub_ofNat_ne_zero hqLtOrd (by omega) (by omega)
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at h3g.hFh, 8) (by omega) hdNe hr3
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at h3g.hFh, 9) (gl_lt_order_of_le_65536 (by decide)) hr4
      obtain ⟨_, f6, hf6, hr6⟩ := elim_loadY_idx (by ps_at h3g.hFh, 10)
        (by dsimp only; rw [hi0N]; unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag H4MemLayout.roundFvs at hndLt; omega) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadE_abs (by ps_at h3g.hFh, 11) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_setA0 (by ps_at h3g.hFh, 12) hr7; dsimp only at hr8
      obtain ⟨f9, hf9, hr9⟩ := elim_movJ (by ps_at h3g.hFh, 13) hr8; dsimp only at hr9
      obtain ⟨f10, hf10, hr10⟩ := elim_horner_full (sp.resLen - 1) rfl (by ps_at h3g.hFh, 14)
        (by unfold H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.maxResidual Goldilocks.order at *; omega) hr9; dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeE_abs (by ps_at h3g.hFh, 15) (gl_lt_order_of_le_65536 (by decide)) hr10; dsimp only at hr11
      obtain ⟨_, f12, hf12, hr12⟩ := elim_loadA0_abs (by ps_at h3g.hFh, 16) (gl_lt_order_of_le_65536 (by decide)) hr11; dsimp only at hr12
      obtain ⟨_, f13, hf13, hr13⟩ := elim_loadE_idx (by ps_at h3g.hFh, 17)
        (by dsimp only; rw [mw_ne (by decide), hi0N]; unfold H4MemLayout.nodes H4MemLayout.leafY H4MemLayout.leafFv H4MemLayout.leafTag at hndLt; omega) hr12
      dsimp only at hr13
      obtain ⟨_, f14, hf14, hr14⟩ := elim_subMem_abs (by ps_at h3g.hFh, 18) (gl_lt_order_of_le_65536 (by decide)) hr13; dsimp only at hr14
      obtain ⟨heq0, f15, hf15, hr15⟩ := elim_assertE0 (by ps_at h3g.hFh, 19) hr14; dsimp only at heq0 hr15
      obtain ⟨_, f16, hf16, hr16⟩ := elim_storeA0_abs (by ps_at h3g.hFh, 20) (gl_lt_order_of_le_65536 (by decide)) hr15; dsimp only at hr16
      obtain ⟨sN, hsN, hr16⟩ : ∃ sN, sN = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f16 sN = some true := ⟨_, rfl, hr16⟩
      have hhornerEq : evalHornerMem sL.mem H4MemLayout.residual (sL.mem (sp.L.roundYs + idx)) (sp.resLen - 1)
          (sL.mem H4MemLayout.constZero) = evalUnivariateHorner residual (foldedQueries[idx]'(by omega)).1 := by
        rw [hkpL H4MemLayout.constZero ⟨by decide, by decide⟩, hzero,
          hkpL (sp.L.roundYs + idx) ⟨by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.t0; omega⟩, hry idx (by omega)]
        exact evalHornerMem_eq_evalUnivariateHorner (d := sp.resLen - 1) (by omega)
          (fun k hk => by
            rw [hkpL (H4MemLayout.residual + k) ⟨by unfold H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.i0; omega,
              by unfold H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.t0; omega⟩]
            exact hresM k (by omega)) _
      have hfvEq : (foldedQueries[idx]'(by omega)).2 = evalUnivariateHorner residual (foldedQueries[idx]'(by omega)).1 := by
        rw [mw_eq, mw_ne (by unfold H4MemLayout.roundFvs H4MemLayout.t0; omega),
          mw_ne (by decide), hi0N,
          hkpL _ ⟨by unfold H4MemLayout.roundFvs H4MemLayout.i0; omega, by unfold H4MemLayout.roundFvs H4MemLayout.t0; omega⟩,
          hrf idx (by omega), hhornerEq] at heq0
        exact ext5_eq_of_sub_eq_zero heq0
      have hkeepN : MemKept sL.mem sN.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0) := fun a ha => by
        rw [hsN]; dsimp only; rw [mw_ne ha.1, mw_ne ha.2]
      obtain ⟨fF, sF, hfF, hstepF, hstF, htail, hkpF, hrF⟩ :=
        ih (by omega) (by rw [hsN])
          (by rw [hsN]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by decide), hi0L, gl_ofNat_add, show idx + 1 = qCount - r by omega])
          (fun a ha => by rw [hkeepN a ha, hkpL a ha]) hr16
      refine ⟨fF, sF,
        by have h10 : f10 < fL := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10; omega
           clear * - h10 hf11 hf12 hf13 hf14 hf15 hf16 hfF; omega,
        by rw [hsN] at hstepF; dsimp only at hstepF; omega, hstF, ?_,
        fun a ha => by rw [hkpF a ha, hkeepN a ha], hrF⟩
      intro j hj
      cases j with
      | zero => simpa only [Nat.add_zero] using hfvEq
      | succ j' =>
        have hsub : qCount - (r + 1) + (j' + 1) = qCount - r + j' := by omega
        simpa only [hsub] using htail j' (by omega)
  obtain ⟨fF, sF, hfF, hstepF, hstF, hresF, hkpF, hrF⟩ :=
    hloop qCount (le_refl _) hst (by simpa using hi0) (fun _ _ => rfl) hrun
  exact ⟨fF, sF, hfF, hstepF, hstF,
    fun i hi => by simpa only [Nat.sub_self, Nat.zero_add] using hresF i hi, hkpF, hrF⟩

/-- **Phase 3g Round Tail (`pcs.phase3g → pcs.phase3b + 1`):**
Handles BOTH non-final rounds (`r + 1 < sp.numRounds`: sample `shiftRand`, glue 2 next OODs +
`qCount` folded queries, copy `nextRoot → curRoot`, increment `rCur`) and the final round
(`r + 1 = sp.numRounds`: assert `evalUnivariateHorner residual pt = fv` for every query,
increment `rCur`). -/
theorem phase3g_round_spec {sp : ScheduleParams} {pcs : SubPc} {r qCount foldStart fuel : Nat}
    {ch0 : V7Challenger} {pend0 : ChPend} {curRoot nextRoot : Digest64}
    {cl0 p0 p1 v0 v1 : GoldilocksExt5} {glued0 : Array GluedClaim}
    {residual : Array GoldilocksExt5} {foldedQueries : Array (GoldilocksExt5 × GoldilocksExt5)}
    {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hndLt : sp.L.nodes + 4096 < Goldilocks.order)
    (hoodN : sp.oodN = 2)
    (hrLt : r < sp.numRounds) (hnrLt : sp.numRounds ≤ 8)
    (hqLe : qCount ≤ sp.L.maxQueries) (hfqSz : foldedQueries.size = qCount)
    (hglLe : r + 1 < sp.numRounds → glued0.size + 2 + qCount ≤ H4MemLayout.maxGlued)
    (hres : r + 1 = sp.numRounds →
      sp.resLen = residual.size ∧ 0 < sp.resLen ∧ sp.resLen ≤ H4MemLayout.maxResidual ∧
      MemHasExt5Array s.mem H4MemLayout.residual residual)
    (hst : s.st = pcs.phase3g)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 pend0 s)
    (hgl : GluedMem s.mem glued0)
    (hrCur : (s.mem H4MemLayout.rCur).c0 = Goldilocks.ofNat r)
    (hrQ : s.mem H4MemLayout.rCurQ = GoldilocksExt5.embed (Goldilocks.ofNat qCount))
    (hrFs : s.mem H4MemLayout.rCurFs = GoldilocksExt5.embed (Goldilocks.ofNat foldStart))
    (hcl : s.mem H4MemLayout.claim = cl0)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.curRootW curRoot)
    (hnextRoot : r + 1 < sp.numRounds → MemHasDigestW8 s.mem H4MemLayout.nextRootW nextRoot)
    (hoodMem : r + 1 < sp.numRounds →
      s.mem H4MemLayout.oodPts = p0 ∧ s.mem (H4MemLayout.oodPts + 1) = p1 ∧
      s.mem H4MemLayout.oodVals = v0 ∧ s.mem (H4MemLayout.oodVals + 1) = v1)
    (hry : ∀ i (hi : i < qCount), s.mem (sp.L.roundYs + i) = (foldedQueries[i]'(by omega)).1)
    (hrf : ∀ i (hi : i < qCount), s.mem (sp.L.roundFvs + i) = (foldedQueries[i]'(by omega)).2)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (ch1 : V7Challenger) (pend1 : ChPend) (cl1 : GoldilocksExt5)
      (root1 : Digest64) (glued1 : Array GluedClaim) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3b + 1 ∧
      (r + 1 = sp.numRounds →
        ch1 = ch0 ∧ pend1 = pend0 ∧ cl1 = cl0 ∧ root1 = curRoot ∧ glued1 = glued0 ∧
        ∀ i (hi : i < qCount),
          (foldedQueries[i]'(by omega)).2 = evalUnivariateHorner residual (foldedQueries[i]'(by omega)).1) ∧
      (r + 1 < sp.numRounds →
        pend1 = .empty ∧ root1 = nextRoot ∧
        ∃ shiftRand : GoldilocksExt5,
          (ChStuckOnTape tape ∨ sampleChallengeExt5With blake2bWhirOracle (pend0.apply ch0) = some (ch1, shiftRand)) ∧
          let total := 2 + qCount
          let spows := powersExt5 shiftRand (total + 1)
          cl1 = (List.range' 0 qCount).foldl
            (fun a j => a.add ((spows[3 + j]!).mul (foldedQueries[j]!).2))
            ((cl0.add (spows[1]!.mul v0)).add (spows[2]!.mul v1)) ∧
          glued1 = glued0 ++
            #[{ foldStart := foldStart, scalar := spows[1]!, point := p0 },
              { foldStart := foldStart, scalar := spows[2]!, point := p1 }] ++
            Array.ofFn (n := qCount) fun j =>
              { foldStart := foldStart, scalar := spows[3 + j.val]!,
                point := (foldedQueries[j.val]'(by omega)).1 }) ∧
      ChMemInv ch1 pend1 s' ∧ CoreFrame sp s' ∧ GluedMem s'.mem glued1 ∧
      MemHasDigestW8 s'.mem H4MemLayout.curRootW root1 ∧
      s'.mem H4MemLayout.claim = cl1 ∧
      s'.mem H4MemLayout.rCur = GoldilocksExt5.embed (Goldilocks.ofNat (r + 1)) ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.ret0 ∧
        a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.combRand ∧ a ≠ H4MemLayout.crPow ∧
        a ≠ H4MemLayout.claim ∧ a ≠ H4MemLayout.gluedCnt ∧ a ≠ H4MemLayout.rCur ∧
        a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.curRootW ≤ a ∧ a < H4MemLayout.curRootW + 8) ∧
        ¬(H4MemLayout.gluedCoeff ≤ a ∧ a < H4MemLayout.gluedStart + H4MemLayout.maxGlued)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hb := subPc_ofOffset_bounds sp hpcs
  have h3g := peel_phase3g hs.hPhase3g
  have h3gLt : pcs.phase3g + 132 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hglStartEnd : H4MemLayout.gluedStart + H4MemLayout.maxGlued ≤ sp.L.roundYs := by
    unfold H4MemLayout.roundYs H4MemLayout.queries H4MemLayout.residual H4MemLayout.maxResidual
      H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega
  have hryGe1804 : 1804 ≤ sp.L.roundYs := by
    unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at hglStartEnd; omega
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at h3g.hHead, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  by_cases hfin : r + 1 = sp.numRounds
  · -- Final round: branch taken to `b + 39`!
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at h3g.hHead, 1) (by omega)
      (by dsimp only; rw [hrCur, show sp.numRounds - 1 = r by omega]) hr1; dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at h3g.hFh, 4) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
    obtain ⟨s3, hs3, hr3⟩ : ∃ s3, s3 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f3 s3 = some true := ⟨_, rfl, hr3⟩
    have ⟨hresLen, hresPos, hresLe, hresM⟩ := hres hfin
    obtain ⟨f4, s4, hf4, hstep4, hst4, hfhOk, hkp4, hr4⟩ :=
      phase3g_fhLoop (residual := residual) (foldedQueries := foldedQueries) h3g hpcs hndLt hresLen hresPos hresLe hqLe hfqSz
        (by rw [hs3]) (by rw [hs3]; dsimp only; rw [mw_ne (by decide)]; exact hf.hsc.1)
        (by rw [hs3]; dsimp only; rw [mw_ne (by decide), hrQ])
        (by rw [hs3]; dsimp only; rw [mw_eq]; rfl)
        (fun k hk => by rw [hs3]; dsimp only; rw [mw_ne (by unfold H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.i0; omega)]; exact hresM k hk)
        (fun i hi => by rw [hs3]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0; omega)]; exact hry i hi)
        (fun i hi => by rw [hs3]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0 H4MemLayout.roundFvs; omega)]; exact hrf i hi)
        hr3
    obtain ⟨_, f5, hf5, hr5⟩ := elim_incMem (by rw [hst4]; ps_at h3g.hRNext, 0) (by ps_at h3g.hRNext, 1)
      (gl_lt_order_of_le_65536 (by decide)) hr4
    obtain ⟨s5, hs5, hr5⟩ : ∃ s5, s5 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f5 s5 = some true := ⟨_, rfl, hr5⟩
    have hkp5 : MemKept s.mem s5.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0 ∧ a ≠ H4MemLayout.rCur) := fun a ha => by
      rw [hs5]; dsimp only; rw [mw_ne ha.2.2, hkp4 a ⟨ha.1, ha.2.1⟩, hs3]; dsimp only; rw [mw_ne ha.1]
    exact ⟨ch0, pend0, cl0, curRoot, glued0, f5, s5, by omega,
      by rw [hs5]; rw [hs3] at hstep4; dsimp only at hstep4 ⊢; omega, by rw [hs5],
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, hfhOk⟩, fun hlt => by omega,
      chMemInv_mem_congr_core hch (by rw [hs5]; rw [hs3] at hstep4; dsimp only at hstep4 ⊢; omega)
        (fun a ha => hkp5 a ⟨by have := chCoreAddr_bounds ha; unfold H4MemLayout.i0; omega,
          by have := chCoreAddr_bounds ha; unfold H4MemLayout.t0; omega,
          by have := chCoreAddr_bounds ha; unfold H4MemLayout.rCur; omega⟩),
      coreFrame_of_ge_bitrev hf
        (b2NextHOk_preserved hf.hnext (by rw [hs5]; rw [hs3] at hstep4; dsimp only at hstep4 ⊢; omega) (hkp5 _ ⟨by decide, by decide, by decide⟩))
        (fun a ha => hkp5 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.t0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.rCur at *; omega⟩)
        (fun a ha => hkp5 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.t0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.rCur at *; omega⟩),
      gluedMem_of_ge_bitrev hgl (hkp5 _ ⟨by decide, by decide, by decide⟩)
        (fun a ha => hkp5 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.t0 at *; omega, by unfold H4MemLayout.bitrevT0 H4MemLayout.rCur at *; omega⟩),
      (fun j hj => by rw [hkp5 _ ⟨by unfold H4MemLayout.curRootW H4MemLayout.i0; omega,
        by unfold H4MemLayout.curRootW H4MemLayout.t0; omega, by unfold H4MemLayout.curRootW H4MemLayout.rCur; omega⟩, hroot j hj]),
      (by rw [hkp5 _ ⟨by decide, by decide, by decide⟩, hcl]),
      (by rw [hs5]; dsimp only; rw [mw_eq,
            hkp4 _ ⟨by decide, by decide⟩, hs3]; dsimp only; rw [mw_ne (by decide), hrCur,
            show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]),
      (fun a ha => hkp5 a ⟨ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1⟩),
      hr5⟩
  · -- Non-final round (`r + 1 < sp.numRounds`): sample `shiftRand`, glue 2 OODs + `qCount` queries, `copyW8 nextRoot curRoot`, `rCur += 1`!
    have hrLt1 : r + 1 < sp.numRounds := by omega
    have hglLe' := hglLe hrLt1
    have hnextR := hnextRoot hrLt1
    have ⟨hp0, hp1, hv0, hv1⟩ := hoodMem hrLt1
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3g.hHead, 1) (by omega)
      (by dsimp only; rw [hrCur]
          exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)) hr1
    -- `2`: `call chSampExt5` → `shiftRand`
    obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at h3g.hHead, 2) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
    obtain ⟨_, ch1, shiftRand, f4, s4, hf4, hstep4, hst4, hsampSR, hret4, hch4, hf4', hkept4, hr4⟩ :=
      call_chSampExt5 hs hpcs rfl
        (coreFrame_of_ge_bitrev hf
          (b2NextHOk_preserved hf.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
          (fun a ha => by dsimp only; rw [mw_ne (by omega)])
          (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)]))
        (chMemInv_mem_congr_core hch (by dsimp only; omega) (fun a ha => by
          have := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hr3
    have hkeep4 : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 → a ≠ H4MemLayout.raL2 →
        a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
        a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
        s4.mem a = s.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
      rw [hkept4 a ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩]; dsimp only; rw [mw_ne h2]
    -- `3..8`: `combRand := shiftRand; crPow := shiftRand; arg0 := rCurFs; call glueOod`
    obtain ⟨_, f5, hf5, hr5⟩ := elim_loadE_abs (by rw [hst4]; ps_at h3g.hHead, 3) (gl_lt_order_of_le_65536 (by decide)) hr4
    obtain ⟨_, f6, hf6, hr6⟩ := elim_storeE_abs (by ps_at h3g.hHead, 4) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
    obtain ⟨_, f7, hf7, hr7⟩ := elim_storeE_abs (by ps_at h3g.hHead, 5) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
    obtain ⟨_, f8, hf8, hr8⟩ := elim_loadA0_abs (by ps_at h3g.hHead, 6) (gl_lt_order_of_le_65536 (by decide)) hr7; dsimp only at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_storeA0_abs (by ps_at h3g.hHead, 7) (gl_lt_order_of_le_65536 (by decide)) hr8; dsimp only at hr9
    obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by ps_at h3g.hHead, 8) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
    have hnot4_4 : ∀ a, a ≠ H4MemLayout.combRand → a ≠ H4MemLayout.crPow → a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.raL0 →
        ∀ v1 v2 v3 v4, memWrite (memWrite (memWrite (memWrite s4.mem H4MemLayout.combRand v1) H4MemLayout.crPow v2)
          H4MemLayout.arg0 v3) H4MemLayout.raL0 v4 a = s4.mem a := fun a h1 h2 h3 h4 _ _ _ _ => by
      rw [mw_ne h4, mw_ne h3, mw_ne h2, mw_ne h1]
    have hgl4 : GluedMem s4.mem glued0 :=
      gluedMem_of_ge_bitrev hgl
        (hkeep4 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fun a ha => hkeep4 a (chUnchanged_ge_616 (by unfold H4MemLayout.bitrevT0 at *; omega))
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL1 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL2 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.tmpSt at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.subI2 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega))
    obtain ⟨f11, s11, hf11, hstep11, hst11, hglCnt11, hgc0, hgc1, hgy0, hgy1, hgs0, hgs1, hcl11, hcr11, hkept11, hr11⟩ :=
      sub_glueOod_spec (cnt := glued0.size) (foldStart := foldStart) (p0 := p0) (p1 := p1) (v0 := v0) (v1 := v1)
        (claimIn := cl0) (crIn := shiftRand) (combR := shiftRand) hs.hGlueOod hoodN rfl
        (by dsimp only; rw [hnot4_4 _ (by decide) (by decide) (by decide) (by decide), hgl4.2.1]) (by omega)
        (by dsimp only; rw [mw_ne (by decide), mw_eq]; apply congrArg GoldilocksExt5.embed
            rw [mw_ne (by decide), mw_ne (by decide), hkeep4 _ (chUnchanged_580_599 (by decide) (by decide))
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hrFs, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]; rfl)
        (by dsimp only; rw [hnot4_4 _ (by decide) (by decide) (by decide) (by decide),
            hkeep4 _ (chUnchanged_ge_616 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide), hp0])
        (by dsimp only; rw [hnot4_4 _ (by decide) (by decide) (by decide) (by decide),
            hkeep4 _ (chUnchanged_ge_616 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide), hp1])
        (by dsimp only; rw [hnot4_4 _ (by decide) (by decide) (by decide) (by decide),
            hkeep4 _ (chUnchanged_ge_616 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide), hv0])
        (by dsimp only; rw [hnot4_4 _ (by decide) (by decide) (by decide) (by decide),
            hkeep4 _ (chUnchanged_ge_616 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide), hv1])
        (by dsimp only; rw [hnot4_4 _ (by decide) (by decide) (by decide) (by decide),
            hkeep4 _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide), hcl])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hret4])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, hret4])
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr10
    -- `9`: `i0 := 0`, then `phase3g_glLoop`!
    obtain ⟨_, f12, hf12, hr12⟩ := elim_storeImm_abs (by rw [hst11]; ps_at h3g.hHead, 9) (gl_lt_order_of_le_65536 (by decide)) hr11
    obtain ⟨s12, hs12, hr12⟩ : ∃ s12, s12 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f12 s12 = some true := ⟨_, rfl, hr12⟩
    have hkeep12_4 : ∀ a, a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.gluedCnt →
        a ≠ H4MemLayout.claim → a ≠ H4MemLayout.crPow → a ≠ H4MemLayout.combRand → a ≠ H4MemLayout.arg0 →
        a ≠ H4MemLayout.raL0 → ¬(H4MemLayout.gluedCoeff ≤ a ∧ a < H4MemLayout.gluedStart + H4MemLayout.maxGlued) →
        s12.mem a = s4.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
      rw [hs12]; dsimp only; rw [mw_ne h1, hkept11 a ⟨h2, h3, h4, h5,
        by intro h; exact h9 ⟨by omega, by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega⟩,
        by intro h; exact h9 ⟨by omega, by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega⟩,
        by intro h; exact h9 ⟨by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff at *; omega, by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega⟩,
        by intro h; exact h9 ⟨by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff at *; omega, by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega⟩,
        by intro h; exact h9 ⟨by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff at *; omega, by omega⟩,
        by intro h; exact h9 ⟨by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff at *; omega, by omega⟩⟩]
      dsimp only; exact hnot4_4 a h6 h5 h7 h8 _ _ _ _
    set oodGlued : Array GluedClaim :=
      #[{ foldStart := foldStart, scalar := shiftRand, point := p0 },
        { foldStart := foldStart, scalar := shiftRand.mul shiftRand, point := p1 }]
    have hgl12 : GluedMem s12.mem (glued0 ++ oodGlued) := by
      refine ⟨by simp [oodGlued]; omega, by rw [hs12]; dsimp only; rw [mw_ne (by decide), hglCnt11]; simp [oodGlued], fun k hk => ?_⟩
      by_cases hlt : k < glued0.size
      · rw [Array.getElem_append_left hlt]
        have hkp := hgl4.2.2 k hlt
        refine ⟨?_, ?_, ?_⟩
        · rw [hs12]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gluedCoeff; omega),
            hkept11 _ ⟨by unfold H4MemLayout.subI0 H4MemLayout.gluedCoeff; omega, by unfold H4MemLayout.gluedCnt H4MemLayout.gluedCoeff; omega,
              by unfold H4MemLayout.claim H4MemLayout.gluedCoeff; omega, by unfold H4MemLayout.crPow H4MemLayout.gluedCoeff; omega,
              by omega, by omega, by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
              by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
              by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
              by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega⟩]
          dsimp only; rw [hnot4_4 _ (by unfold H4MemLayout.combRand H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.crPow H4MemLayout.gluedCoeff; omega) (by unfold H4MemLayout.arg0 H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.raL0 H4MemLayout.gluedCoeff; omega), hkp.1]
        · rw [hs12]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega),
            hkept11 _ ⟨by unfold H4MemLayout.subI0 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega, by unfold H4MemLayout.gluedCnt H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega,
              by unfold H4MemLayout.claim H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega, by unfold H4MemLayout.crPow H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega,
              by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
              by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
              by omega, by omega, by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
              by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega⟩]
          dsimp only; rw [hnot4_4 _ (by unfold H4MemLayout.combRand H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.crPow H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega) (by unfold H4MemLayout.arg0 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.raL0 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega), hkp.2.1]
        · rw [hs12]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega),
            hkept11 _ ⟨by unfold H4MemLayout.subI0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega,
              by unfold H4MemLayout.gluedCnt H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega,
              by unfold H4MemLayout.claim H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega,
              by unfold H4MemLayout.crPow H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega,
              by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
              by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
              by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
              by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
              by omega, by omega⟩]
          dsimp only; rw [hnot4_4 _ (by unfold H4MemLayout.combRand H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.crPow H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.arg0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.raL0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega), hkp.2.2]
      · have h2 : k = glued0.size ∨ k = glued0.size + 1 := by simp [oodGlued] at hk; omega
        rcases h2 with rfl | rfl
        · rw [Array.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, oodGlued]
          exact ⟨by rw [hs12]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gluedCoeff; omega), hgc0]; rfl,
            by rw [hs12]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega), hgy0]; rfl,
            by rw [hs12]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega), hgs0]; rfl⟩
        · rw [Array.getElem_append_right (by omega)]
          simp only [show glued0.size + 1 - glued0.size = 1 by omega, oodGlued]
          exact ⟨by rw [hs12]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gluedCoeff; omega), hgc1]; rfl,
            by rw [hs12]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega), hgy1]; rfl,
            by rw [hs12]; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega), hgs1]; rfl⟩
    obtain ⟨f13, s13, hf13, hstep13, hst13, hcl13, hgl13, hkept13, hr13⟩ :=
      phase3g_glLoop (qCount := qCount) (foldStart := foldStart) (cnt0 := glued0.size + 2)
        (shiftRand := shiftRand) (cr0 := (shiftRand.mul shiftRand).mul shiftRand)
        (cl0 := (cl0.add (v0.mul shiftRand)).add (v1.mul (shiftRand.mul shiftRand)))
        (glued0 := glued0 ++ oodGlued) (foldedQueries := foldedQueries) h3g hpcs hndLt hqLe
        (by simp [oodGlued]) (by omega) hfqSz (by rw [hs12])
        (by rw [hkeep12_4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold H4MemLayout.rCurQ H4MemLayout.gluedCoeff; omega),
            hkeep4 _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide), hrQ])
        (by rw [hkeep12_4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold H4MemLayout.rCurFs H4MemLayout.gluedCoeff; omega),
            hkeep4 _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide), hrFs])
        (by rw [hs12]; dsimp only; rw [mw_eq]; rfl)
        (by rw [hs12]; dsimp only; rw [mw_ne (by decide), hkept11 _ ⟨by decide, by decide, by decide, by decide,
              by unfold H4MemLayout.combRand H4MemLayout.gluedCoeff; omega, by unfold H4MemLayout.combRand H4MemLayout.gluedCoeff; omega,
              by unfold H4MemLayout.combRand H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega, by unfold H4MemLayout.combRand H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega,
              by unfold H4MemLayout.combRand H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega,
              by unfold H4MemLayout.combRand H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega⟩]
            dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, hret4])
        (by rw [hs12]; dsimp only; rw [mw_ne (by decide), hcr11])
        (by rw [hs12]; dsimp only; rw [mw_ne (by decide), hcl11])
        hgl12
        (fun i hi => by rw [hkeep12_4 _ (by unfold H4MemLayout.i0; omega) (by unfold H4MemLayout.subI0; omega)
              (by unfold H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.claim; omega) (by unfold H4MemLayout.crPow; omega)
              (by unfold H4MemLayout.combRand; omega) (by unfold H4MemLayout.arg0; omega) (by unfold H4MemLayout.raL0; omega) (by omega),
            hkeep4 _ (chUnchanged_ge_616 (by omega)) (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.raL1; omega)
              (by unfold H4MemLayout.raL2; omega) (by unfold H4MemLayout.ret0; omega) (by unfold H4MemLayout.tmpSt; omega)
              (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.subI2; omega) (by unfold H4MemLayout.subT0; omega)
              (by unfold H4MemLayout.subT1; omega) (by unfold H4MemLayout.subT2; omega), hry i hi])
        (fun i hi => by rw [hkeep12_4 _ (by unfold H4MemLayout.i0 H4MemLayout.roundFvs; omega) (by unfold H4MemLayout.subI0 H4MemLayout.roundFvs; omega)
              (by unfold H4MemLayout.gluedCnt H4MemLayout.roundFvs; omega) (by unfold H4MemLayout.claim H4MemLayout.roundFvs; omega)
              (by unfold H4MemLayout.crPow H4MemLayout.roundFvs; omega) (by unfold H4MemLayout.combRand H4MemLayout.roundFvs; omega)
              (by unfold H4MemLayout.arg0 H4MemLayout.roundFvs; omega) (by unfold H4MemLayout.raL0 H4MemLayout.roundFvs; omega)
              (by unfold H4MemLayout.roundFvs; omega),
            hkeep4 _ (chUnchanged_ge_616 (by unfold H4MemLayout.roundFvs; omega)) (by unfold H4MemLayout.raL0 H4MemLayout.roundFvs; omega)
              (by unfold H4MemLayout.raL1 H4MemLayout.roundFvs; omega) (by unfold H4MemLayout.raL2 H4MemLayout.roundFvs; omega)
              (by unfold H4MemLayout.ret0 H4MemLayout.roundFvs; omega) (by unfold H4MemLayout.tmpSt H4MemLayout.roundFvs; omega)
              (by unfold H4MemLayout.subI0 H4MemLayout.roundFvs; omega) (by unfold H4MemLayout.subI2 H4MemLayout.roundFvs; omega)
              (by unfold H4MemLayout.subT0 H4MemLayout.roundFvs; omega) (by unfold H4MemLayout.subT1 H4MemLayout.roundFvs; omega)
              (by unfold H4MemLayout.subT2 H4MemLayout.roundFvs; omega), hrf i hi]) hr12
    -- `35..38`: `copyW8 nextRootW curRootW; jmp b+56`, then `56..57`: `rCur += 1; jmp rLoop`!
    obtain ⟨_, f14, hf14, hr14⟩ := elim_storeImm_abs (by rw [hst13]; ps_at h3g.hFh, 0) (gl_lt_order_of_le_65536 (by decide)) hr13
    obtain ⟨_, f15, hf15, hr15⟩ := elim_storeImm_abs (by ps_at h3g.hFh, 1) (gl_lt_order_of_le_65536 (by decide)) hr14; dsimp only at hr15
    obtain ⟨_, f16, hf16, hr16⟩ := elim_storeImm_abs (by ps_at h3g.hFh, 2) (gl_lt_order_of_le_65536 (by decide)) hr15; dsimp only at hr16
    obtain ⟨f17, s17, hf17, hstep17, hst17, hcp17, hkept17, hr17⟩ :=
      sub_copyW8_spec (src := H4MemLayout.nextRootW) (dst := H4MemLayout.curRootW) hs.hCopyW8 rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
        (by decide) (by decide)
        (fun k hk => ⟨by unfold H4MemLayout.curRootW H4MemLayout.raL0; omega, by unfold H4MemLayout.curRootW H4MemLayout.arg0; omega,
          by unfold H4MemLayout.curRootW H4MemLayout.arg1; omega, by unfold H4MemLayout.curRootW H4MemLayout.subI0; omega⟩)
        (fun k hk => by unfold H4MemLayout.nextRootW H4MemLayout.subI0; omega)
        (fun i hi j hj => by unfold H4MemLayout.curRootW H4MemLayout.nextRootW; omega)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.1 hr16
    obtain ⟨f18, hf18, hr18⟩ := elim_jmp (by rw [hst17]; ps_at h3g.hFh, 3) hr17
    obtain ⟨_, f19, hf19, hr19⟩ := elim_incMem (by ps_at h3g.hRNext, 0) (by ps_at h3g.hRNext, 1)
      (gl_lt_order_of_le_65536 (by decide)) hr18; dsimp only at hr19
    obtain ⟨s19, hs19, hr19⟩ : ∃ s19, s19 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f19 s19 = some true := ⟨_, rfl, hr19⟩
    -- Unify powers `((shiftRand * shiftRand) * shiftRand) * powExt5 shiftRand j = (powersExt5 shiftRand (2 + qCount + 1))[3 + j]!`:
    have hpSpec := powersExt5_spec shiftRand (2 + qCount + 1)
    have hp1 : (powersExt5 shiftRand (2 + qCount + 1))[1]! = shiftRand := by
      rw [getElem!_pos _ 1 (by omega), hpSpec.2 1 (by omega) (by omega)]
      apply toModel_injective; simp only [powExt5, ext5_toModel_mul, ext5_toModel_one]; ring
    have hp2 : (powersExt5 shiftRand (2 + qCount + 1))[2]! = shiftRand.mul shiftRand := by
      rw [getElem!_pos _ 2 (by omega), hpSpec.2 2 (by omega) (by omega)]
      apply toModel_injective; simp only [powExt5, ext5_toModel_mul, ext5_toModel_one]; ring
    have hp3j : ∀ j < qCount, (powersExt5 shiftRand (2 + qCount + 1))[3 + j]! =
        ((shiftRand.mul shiftRand).mul shiftRand).mul (powExt5 shiftRand j) := by
      intro j hj
      rw [getElem!_pos _ (3 + j) (by omega), hpSpec.2 (3 + j) (by omega) (by omega)]
      induction j with
      | zero =>
        apply toModel_injective; simp only [powExt5, ext5_toModel_mul, ext5_toModel_one]; ring
      | succ k ih =>
        rw [show 3 + (k + 1) = (3 + k) + 1 by omega]
        unfold powExt5; rw [ih (by omega)]; apply toModel_injective; simp only [ext5_toModel_mul]; ring
    have hkeepAll : MemKept s.mem s19.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.ret0 ∧
        a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.combRand ∧ a ≠ H4MemLayout.crPow ∧
        a ≠ H4MemLayout.claim ∧ a ≠ H4MemLayout.gluedCnt ∧ a ≠ H4MemLayout.rCur ∧
        a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t0 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.curRootW ≤ a ∧ a < H4MemLayout.curRootW + 8) ∧
        ¬(H4MemLayout.gluedCoeff ≤ a ∧ a < H4MemLayout.gluedStart + H4MemLayout.maxGlued)) := by
      intro a ⟨hchU, hra0, hra1, hra2, harg0, harg1, hret0, htmp, hcomb, hcrP, hclA, hglC, hrC,
        hi0A, _ht0A, hsi0, hsi2, hst0, hst1, hst2, hnotCur, hnotGl⟩
      rw [hs19]; dsimp only
      rw [mw_ne hrC, hkept17 a ⟨hsi0, hnotCur⟩]
      dsimp only; rw [mw_ne hra0, mw_ne harg1, mw_ne harg0,
        hkept13 a ⟨hi0A, hglC, hclA, hcrP, hnotGl⟩,
        hkeep12_4 a hi0A hsi0 hglC hclA hcrP hcomb harg0 hra0 hnotGl,
        hkeep4 a hchU hra0 hra1 hra2 hret0 htmp hsi0 hsi2 hst0 hst1 hst2]
    have hkeep19_13 : ∀ a, a ≠ H4MemLayout.rCur → a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.raL0 →
        a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg0 →
        ¬(H4MemLayout.curRootW ≤ a ∧ a < H4MemLayout.curRootW + 8) → s19.mem a = s13.mem a := fun a h1 h2 h3 h4 h5 h6 => by
      rw [hs19]; dsimp only; rw [mw_ne h1, hkept17 a ⟨h2, h6⟩]; dsimp only; rw [mw_ne h3, mw_ne h4, mw_ne h5]
    have hkeep19_4 : ∀ a, a ≠ H4MemLayout.rCur → a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.subI0 →
        a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 →
        a ≠ H4MemLayout.gluedCnt → a ≠ H4MemLayout.claim → a ≠ H4MemLayout.crPow → a ≠ H4MemLayout.combRand →
        ¬(H4MemLayout.curRootW ≤ a ∧ a < H4MemLayout.curRootW + 8) →
        ¬(H4MemLayout.gluedCoeff ≤ a ∧ a < H4MemLayout.gluedStart + H4MemLayout.maxGlued) →
        s19.mem a = s4.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
      rw [hkeep19_13 a h1 h3 h4 h6 h5 h11, hkept13 a ⟨h2, h7, h8, h9, h12⟩,
        hkeep12_4 a h2 h3 h7 h8 h9 h10 h5 h4 h12]
    have hclEq : (List.range' 0 qCount).foldl
        (fun a i => a.add ((((shiftRand.mul shiftRand).mul shiftRand).mul (powExt5 shiftRand i)).mul (foldedQueries[i]!).2))
        ((cl0.add (v0.mul shiftRand)).add (v1.mul (shiftRand.mul shiftRand))) =
        (List.range' 0 qCount).foldl
          (fun a j => a.add ((powersExt5 shiftRand (2 + qCount + 1))[3 + j]!.mul (foldedQueries[j]!).2))
          ((cl0.add ((powersExt5 shiftRand (2 + qCount + 1))[1]!.mul v0)).add
            ((powersExt5 shiftRand (2 + qCount + 1))[2]!.mul v1)) := by
      have hbase : (cl0.add (v0.mul shiftRand)).add (v1.mul (shiftRand.mul shiftRand)) =
          (cl0.add ((powersExt5 shiftRand (2 + qCount + 1))[1]!.mul v0)).add
            ((powersExt5 shiftRand (2 + qCount + 1))[2]!.mul v1) := by
        rw [hp1, hp2]; apply toModel_injective; simp only [ext5_toModel_add, ext5_toModel_mul]; ring
      rw [hbase]
      have hfold : ∀ (k s0 : Nat) (hs : s0 + k ≤ qCount) (acc : GoldilocksExt5),
          (List.range' s0 k).foldl (fun a i => a.add ((((shiftRand.mul shiftRand).mul shiftRand).mul (powExt5 shiftRand i)).mul (foldedQueries[i]!).2)) acc =
          (List.range' s0 k).foldl (fun a j => a.add ((powersExt5 shiftRand (2 + qCount + 1))[3 + j]!.mul (foldedQueries[j]!).2)) acc := by
        intro k; induction k with
        | zero => intro _ _ _; simp only [List.range'_zero, List.foldl_nil]
        | succ m ih =>
          intro s0 hs acc; rw [List.range'_succ, List.foldl_cons, List.foldl_cons, hp3j s0 (by omega)]
          exact ih (s0 + 1) (by omega) _
      exact hfold qCount 0 (by omega) _
    have hglEq : (glued0 ++ oodGlued) ++ Array.ofFn (n := qCount) (fun i =>
        { foldStart := foldStart, scalar := ((shiftRand.mul shiftRand).mul shiftRand).mul (powExt5 shiftRand i.val),
          point := (foldedQueries[i.val]'(by omega)).1 }) =
        glued0 ++
          #[{ foldStart := foldStart, scalar := (powersExt5 shiftRand (2 + qCount + 1))[1]!, point := p0 },
            { foldStart := foldStart, scalar := (powersExt5 shiftRand (2 + qCount + 1))[2]!, point := p1 }] ++
          Array.ofFn (n := qCount) fun j =>
            { foldStart := foldStart, scalar := (powersExt5 shiftRand (2 + qCount + 1))[3 + j.val]!,
              point := (foldedQueries[j.val]'(by omega)).1 } := by
      apply congrArg₂ (· ++ ·)
      · apply congrArg (glued0 ++ ·); simp only [oodGlued, hp1, hp2]
      · apply Array.ext
        · simp only [Array.size_ofFn]
        · intro j hj _; simp only [Array.getElem_ofFn]; rw [hp3j j (by simpa using hj)]
    refine ⟨ch1, .empty, s19.mem H4MemLayout.claim, nextRoot,
      (glued0 ++ oodGlued) ++ Array.ofFn (n := qCount) (fun i =>
        { foldStart := foldStart, scalar := ((shiftRand.mul shiftRand).mul shiftRand).mul (powExt5 shiftRand i.val),
          point := (foldedQueries[i.val]'(by omega)).1 }),
      f19, s19,
      by have h11 : f11 < fuel := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11; omega
         clear * - h11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19; omega,
      by rw [hs19]; rw [hs12] at hstep13; clear * - hstep4 hstep11 hstep13 hstep17; dsimp only at *; omega,
      by rw [hs19], fun h => by omega,
      fun _ => ⟨rfl, rfl, shiftRand, by rcases hsampSR with h | h; exact Or.inr h; exact Or.inl h,
        by rw [hkeep19_13 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.claim H4MemLayout.curRootW; omega),
          hcl13, hclEq], hglEq⟩,
      chMemInv_mem_congr_core hch4 (by rw [hs19]; rw [hs12] at hstep13; clear * - hstep11 hstep13 hstep17; dsimp only at *; omega)
        (fun a ha => by
          have hcb := chCoreAddr_bounds ha
          exact hkeep19_4 a (by unfold H4MemLayout.rCur; omega) (by unfold H4MemLayout.i0; omega)
            (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.arg0; omega)
            (by unfold H4MemLayout.arg1; omega) (by unfold H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.claim; omega)
            (by unfold H4MemLayout.crPow; omega) (by unfold H4MemLayout.combRand; omega)
            (by unfold H4MemLayout.curRootW; omega) (by unfold H4MemLayout.gluedCoeff; omega)),
      coreFrame_preserved hf4'
        (b2NextHOk_preserved hf4'.hnext (by rw [hs19]; rw [hs12] at hstep13; clear * - hstep11 hstep13 hstep17; dsimp only at *; omega)
          (hkeep19_4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by unfold H4MemLayout.b2NextH H4MemLayout.curRootW; omega)
            (by unfold H4MemLayout.b2NextH H4MemLayout.gluedCoeff; omega)))
        (fun a ha => hkeep19_4 a (by unfold H4MemLayout.raL0 H4MemLayout.rCur at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.subI0 at *; omega)
          (by omega) (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.gluedCnt at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.claim at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.crPow at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.combRand at *; omega) (by unfold H4MemLayout.raL0 H4MemLayout.curRootW at *; omega)
          (by unfold H4MemLayout.raL0 H4MemLayout.gluedCoeff at *; omega))
        (fun a ha => hkeep19_4 a (by unfold H4MemLayout.bitrevT0 H4MemLayout.rCur at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.gluedCnt at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.claim at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.crPow at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.combRand at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.curRootW at *; omega)
          (by unfold H4MemLayout.bitrevT3 H4MemLayout.gluedCoeff at *; omega))
        (fun a ha => by
          have hnd3468 := nodes_ge_3468 sp.L
          exact hkeep19_4 a (by unfold H4MemLayout.rCur; omega) (by unfold H4MemLayout.i0; omega)
            (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.arg0; omega)
            (by unfold H4MemLayout.arg1; omega) (by unfold H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.claim; omega)
            (by unfold H4MemLayout.crPow; omega) (by unfold H4MemLayout.combRand; omega)
            (by unfold H4MemLayout.curRootW; omega) (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega)),
      gluedMem_congr hgl13
        (hkeep19_13 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.gluedCnt H4MemLayout.curRootW; omega))
        (fun i hi => ⟨hkeep19_13 _ (by unfold H4MemLayout.rCur H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.subI0 H4MemLayout.gluedCoeff; omega) (by unfold H4MemLayout.raL0 H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.arg1 H4MemLayout.gluedCoeff; omega) (by unfold H4MemLayout.arg0 H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.gluedCoeff; omega),
          hkeep19_13 _ (by unfold H4MemLayout.rCur H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.subI0 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega) (by unfold H4MemLayout.raL0 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.arg1 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega) (by unfold H4MemLayout.arg0 H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega),
          hkeep19_13 _ (by unfold H4MemLayout.rCur H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.subI0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.raL0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.arg1 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.arg0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)
            (by unfold H4MemLayout.curRootW H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff; omega)⟩),
      (fun j hj => by
        rw [hs19]; dsimp only; rw [mw_ne (by unfold H4MemLayout.curRootW H4MemLayout.rCur; omega), hcp17 j hj]
        dsimp only; rw [mw_ne (by unfold H4MemLayout.nextRootW H4MemLayout.raL0; omega),
          mw_ne (by unfold H4MemLayout.nextRootW H4MemLayout.arg1; omega),
          mw_ne (by unfold H4MemLayout.nextRootW H4MemLayout.arg0; omega),
          hkept13 _ ⟨by unfold H4MemLayout.nextRootW H4MemLayout.i0; omega, by unfold H4MemLayout.nextRootW H4MemLayout.gluedCnt; omega,
            by unfold H4MemLayout.nextRootW H4MemLayout.claim; omega, by unfold H4MemLayout.nextRootW H4MemLayout.crPow; omega,
            by unfold H4MemLayout.nextRootW H4MemLayout.gluedCoeff; omega⟩,
          hkeep12_4 _ (by unfold H4MemLayout.nextRootW H4MemLayout.i0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subI0; omega)
            (by unfold H4MemLayout.nextRootW H4MemLayout.gluedCnt; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.claim; omega)
            (by unfold H4MemLayout.nextRootW H4MemLayout.crPow; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.combRand; omega)
            (by unfold H4MemLayout.nextRootW H4MemLayout.arg0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.raL0; omega)
            (by unfold H4MemLayout.nextRootW H4MemLayout.gluedCoeff; omega),
          hkeep4 _ (chUnchanged_432_455 (by unfold H4MemLayout.nextRootW; omega) (by unfold H4MemLayout.nextRootW; omega))
            (by unfold H4MemLayout.nextRootW H4MemLayout.raL0; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.raL1; omega)
            (by unfold H4MemLayout.nextRootW H4MemLayout.raL2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.ret0; omega)
            (by unfold H4MemLayout.nextRootW H4MemLayout.tmpSt; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subI0; omega)
            (by unfold H4MemLayout.nextRootW H4MemLayout.subI2; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subT0; omega)
            (by unfold H4MemLayout.nextRootW H4MemLayout.subT1; omega) (by unfold H4MemLayout.nextRootW H4MemLayout.subT2; omega),
          hnextR j hj]),
      rfl,
      (by rw [hs19]; dsimp only; rw [mw_eq,
            hkept17 _ ⟨by decide, by unfold H4MemLayout.rCur H4MemLayout.curRootW; omega⟩]
          dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept13 _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.rCur H4MemLayout.gluedCoeff; omega⟩,
            hkeep12_4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold H4MemLayout.rCur H4MemLayout.gluedCoeff; omega),
            hkeep4 _ (chUnchanged_580_599 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide), hrCur,
            show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]),
      hkeepAll, hr19⟩

/-! ## 4. Phase 3g Terminal Tail (`whir_tw_loop`, `mle_outer`/`mle_inner`, `phase3g_tail_spec`) -/

/-- `pw_var_loop` (`b + 86 → b + 92`): evaluates `univariateWeightEval y (fullPoint.extract j0 fullPoint.size)`
for `j0 < sp.mIn` into `pwAcc`. -/
private theorem phase3g_pwLoop {sp : ScheduleParams} {pcs : SubPc} {j0 fuel : Nat}
    {fullPoint : Array GoldilocksExt5} {y0 : GoldilocksExt5} {s : FsmState}
    (h3g : Phase3gSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hmIn : sp.mIn ≤ 32) (hfpSz : fullPoint.size = sp.mIn) (hj0 : j0 < sp.mIn)
    (hst : s.st = pcs.phase3g + 86)
    (hj : s.j = Goldilocks.ofNat j0)
    (hy : s.y = y0)
    (hpw : s.mem H4MemLayout.pwAcc = GoldilocksExt5.one)
    (hfp : MemHasExt5Array s.mem H4MemLayout.allAlphas fullPoint)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3g + 92 ∧
      s'.mem H4MemLayout.pwAcc = univariateWeightEval y0 (fullPoint.extract j0 fullPoint.size) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.pwAcc) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have h3gLt : pcs.phase3g + 132 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hloop : ∀ (rem : Nat) (hremPos : 0 < rem) (hremLe : rem ≤ sp.mIn) {fL : Nat} {sL : FsmState}
      {accL yL : GoldilocksExt5},
      sL.st = pcs.phase3g + 86 →
      sL.j = Goldilocks.ofNat (sp.mIn - rem) →
      sL.y = yL →
      sL.mem H4MemLayout.pwAcc = accL →
      MemHasExt5Array sL.mem H4MemLayout.allAlphas fullPoint →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ fF sF, fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3g + 92 ∧
        sF.mem H4MemLayout.pwAcc = (pwLoopFold fullPoint (sp.mIn - rem) rem accL yL).1 ∧
        MemKept sL.mem sF.mem (fun a => a ≠ H4MemLayout.pwAcc) ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hrle fL sL accL yL hstL hjL hyL hpwL hfpL hrL
      set idx := sp.mIn - (r + 1)
      have hjN : sL.j.toNat = idx := by rw [hjL]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_pwTerm (by rw [hstL]; ps_at h3g.hTwMle, 17)
        (by rw [hjN]; unfold H4MemLayout.allAlphas Goldilocks.order; omega) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_mulMem_abs (by ps_at h3g.hTwMle, 18) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
      obtain ⟨_, f3, hf3, hr3⟩ := elim_storeE_abs (by ps_at h3g.hTwMle, 19) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_ySq (by ps_at h3g.hTwMle, 20) hr3; dsimp only at hr4
      obtain ⟨f5, hf5, hr5⟩ := elim_regLin (by ps_at h3g.hTwMle, 21) (by decide) hr4
      simp only [fsmRegSel, regJ] at hr5
      have ha0Eq : (Goldilocks.zero.add (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat 1).mul (sL.j.add Goldilocks.one)) =
          Goldilocks.ofNat (idx + 1) := by
        apply toZMod_injective
        simp only [hjL, gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat, gl_toZMod_zero, gl_toZMod_one]
        push_cast; ring
      have hterm : sL.mem (H4MemLayout.allAlphas + sL.j.toNat) = fullPoint[idx]! := by
        rw [hjN, hfpL idx (by omega), getElem!_pos fullPoint idx (by omega)]
      cases r with
      | zero =>
        obtain ⟨f6, hf6, hr6⟩ := elim_brEq_taken (by ps_at h3g.hTwMle, 22) (by omega)
          (by dsimp only; rw [ha0Eq, show idx + 1 = sp.mIn by omega]) hr5; dsimp only at hr6
        obtain ⟨s6, hs6, hr6⟩ : ∃ s6, s6 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f6 s6 = some true := ⟨_, rfl, hr6⟩
        refine ⟨f6, s6, by omega, by rw [hs6]; dsimp only; omega, by rw [hs6], ?_,
          fun a ha => by rw [hs6]; dsimp only; rw [mw_ne ha], hr6⟩
        rw [hs6]; dsimp only; rw [mw_eq, hterm, hyL, hpwL]
        unfold pwLoopFold; rw [List.range'_succ, List.foldl_cons]; rfl
      | succ r' =>
        obtain ⟨f6, hf6, hr6⟩ := elim_brEq_notTaken (by ps_at h3g.hTwMle, 22) (by omega)
          (by dsimp only; rw [ha0Eq]
              exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)) hr5
        dsimp only at hr6
        obtain ⟨s6, hs6, hr6⟩ : ∃ s6, s6 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f6 s6 = some true := ⟨_, rfl, hr6⟩
        obtain ⟨fF, sF, hfF, hstepF, hstF, hpwF, hkpF, hrF⟩ :=
          ih (accL := ((GoldilocksExt5.one.sub fullPoint[idx]!).add (fullPoint[idx]!.mul yL)).mul accL)
            (yL := yL.mul yL) (by omega) (by omega) (by rw [hs6])
            (by rw [hs6]; dsimp only; rw [hjL, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, show idx + 1 = sp.mIn - (r' + 1) by omega])
            (by rw [hs6]; dsimp only; rw [hyL])
            (by rw [hs6]; dsimp only; rw [mw_eq, hterm, hyL, hpwL])
            (fun k hk => by rw [hs6]; dsimp only; rw [mw_ne (by unfold H4MemLayout.allAlphas H4MemLayout.pwAcc; omega)]; exact hfpL k hk)
            hr6
        refine ⟨fF, sF, by omega, by rw [hs6] at hstepF; dsimp only at hstepF; omega, hstF, ?_,
          fun a ha => by rw [hkpF a ha, hs6]; dsimp only; rw [mw_ne ha], hrF⟩
        rw [hpwF]; unfold pwLoopFold
        symm; rw [List.range'_succ, List.foldl_cons, show idx + 1 = sp.mIn - (r' + 1) by omega]
  obtain ⟨fF, sF, hfF, hstepF, hstF, hpwF, hkpF, hrF⟩ :=
    hloop (sp.mIn - j0) (by omega) (by omega) hst (by rwa [Nat.sub_sub_self (by omega)]) hy hpw hfp hrun
  rw [Nat.sub_sub_self (by omega), ← hfpSz, ← univariateWeightEval_extract_eq y0 fullPoint j0 (by omega)] at hpwF
  exact ⟨fF, sF, hfF, hstepF, hstF, hpwF, hkpF, hrF⟩

/-- `whir_tw_loop` (`b + 76 → b + 98`): evaluates `evalGluedWeight fullPoint glued baseW` into `twAcc`. -/
private theorem phase3g_twLoop {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {fullPoint : Array GoldilocksExt5} {glued : Array GluedClaim} {baseW : GoldilocksExt5} {s : FsmState}
    (h3g : Phase3gSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hmIn : sp.mIn ≤ 32) (hfpSz : fullPoint.size = sp.mIn)
    (hfsLt : ∀ i (hi : i < glued.size), (glued[i]'hi).foldStart < sp.mIn)
    (hst : s.st = pcs.phase3g + 76)
    (hone : s.mem H4MemLayout.constOne = GoldilocksExt5.one)
    (hi0 : (s.mem H4MemLayout.i0).c0 = Goldilocks.ofNat 0)
    (htw : s.mem H4MemLayout.twAcc = baseW)
    (hfp : MemHasExt5Array s.mem H4MemLayout.allAlphas fullPoint)
    (hgl : GluedMem s.mem glued)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ termW f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3g + 98 ∧
      evalGluedWeight fullPoint glued baseW = some termW ∧
      s'.mem H4MemLayout.twAcc = termW ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.pwAcc ∧ a ≠ H4MemLayout.twAcc) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have h3gLt : pcs.phase3g + 132 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  let keep : Nat → Prop := fun a => a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.pwAcc ∧ a ≠ H4MemLayout.twAcc
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ glued.size) {fL : Nat} {sL : FsmState} {accL : GoldilocksExt5},
      sL.st = pcs.phase3g + 76 →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (glued.size - rem) →
      sL.mem H4MemLayout.twAcc = accL →
      MemKept s.mem sL.mem keep →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ fF sF, fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3g + 98 ∧
        sF.mem H4MemLayout.twAcc = (List.range' (glued.size - rem) rem).foldl
          (fun acc i =>
            let g := glued[i]!
            acc.add (g.scalar.mul (univariateWeightEval g.point (fullPoint.extract g.foldStart fullPoint.size)))) accL ∧
        MemKept sL.mem sF.mem keep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL accL hstL hi0L htwL hkpL hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3g.hTwMle, 7) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3g.hTwMle, 8) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3g.hTwMle, 9) hr2; dsimp only at hr3
      have hd0 : ((sL.mem H4MemLayout.gluedCnt).sub (sL.mem H4MemLayout.i0)).c0 = Goldilocks.ofNat 0 := by
        unfold GoldilocksExt5.sub; dsimp only
        rw [hkpL _ ⟨by decide, by decide, by decide⟩, hgl.2.1, hi0L, Nat.sub_zero]; exact gl_sub_self _
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at h3g.hTwMle, 10) (by omega) hd0 hr3; dsimp only at hr4
      obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
      exact ⟨f4, s4, by omega, by rw [hs4]; dsimp only; omega, by rw [hs4], by rw [hs4]; exact htwL,
        fun _ _ => by rw [hs4], hr4⟩
    | succ r ih =>
      intro hrle fL sL accL hstL hi0L htwL hkpL hrL
      set idx := glued.size - (r + 1)
      have hi0N : (sL.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0L]; exact gl_toNat_ofNat_lt (by have := hgl.1; unfold H4MemLayout.maxGlued Goldilocks.order at *; omega)
      have hglCntL : (sL.mem H4MemLayout.gluedCnt).c0 = Goldilocks.ofNat glued.size := by
        rw [hkpL _ ⟨by decide, by decide, by decide⟩, hgl.2.1]
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h3g.hTwMle, 7) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h3g.hTwMle, 8) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h3g.hTwMle, 9) hr2; dsimp only at hr3
      have hdNe : ((sL.mem H4MemLayout.gluedCnt).sub (sL.mem H4MemLayout.i0)).c0 ≠ Goldilocks.ofNat 0 := by
        unfold GoldilocksExt5.sub; dsimp only; rw [hglCntL, hi0L]
        exact gl_sub_ofNat_ne_zero (by have := hgl.1; unfold H4MemLayout.maxGlued Goldilocks.order at *; omega)
          (by have := hgl.1; unfold H4MemLayout.maxGlued Goldilocks.order at *; omega) (by omega)
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at h3g.hTwMle, 10) (by omega) hdNe hr3
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadE_abs (by ps_at h3g.hTwMle, 11) (gl_lt_order_of_le_65536 (by decide)) hr4
      obtain ⟨_, f6, hf6, hr6⟩ := elim_storeE_abs (by ps_at h3g.hTwMle, 12) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at h3g.hTwMle, 13) (gl_lt_order_of_le_65536 (by decide)) hr6; dsimp only at hr7
      obtain ⟨_, f8, hf8, hr8⟩ := elim_loadY_idx (by ps_at h3g.hTwMle, 14)
        (by dsimp only; rw [mw_ne (by decide), hi0N]; have := hgl.1; unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued Goldilocks.order at *; omega) hr7
      dsimp only at hr8
      obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_idx (by ps_at h3g.hTwMle, 15)
        (by dsimp only; rw [mw_ne (by decide), hi0N]; have := hgl.1; unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued Goldilocks.order at *; omega) hr8
      dsimp only at hr9
      obtain ⟨f10, hf10, hr10⟩ := elim_movJ (by ps_at h3g.hTwMle, 16) hr9; dsimp only at hr10
      have hglIdx := hgl.2.2 idx (by omega)
      have hj10 : (memWrite sL.mem H4MemLayout.pwAcc (sL.mem H4MemLayout.constOne) (H4MemLayout.gluedStart + idx)).c0 =
          Goldilocks.ofNat (glued[idx]'(by omega)).foldStart := by
        rw [mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.pwAcc; omega),
          hkpL _ ⟨by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.i0; omega,
            by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.pwAcc; omega,
            by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.twAcc; omega⟩, hglIdx.2.2]; rfl
      have hy10 : memWrite sL.mem H4MemLayout.pwAcc (sL.mem H4MemLayout.constOne) (H4MemLayout.gluedY + idx) =
          (glued[idx]'(by omega)).point := by
        rw [mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.pwAcc; omega),
          hkpL _ ⟨by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.i0; omega,
            by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.pwAcc; omega,
            by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.twAcc; omega⟩, hglIdx.2.1]
      obtain ⟨f11, s11, hf11, hstep11, hst11, hpw11, hkp11, hr11⟩ :=
        phase3g_pwLoop (j0 := (glued[idx]'(by omega)).foldStart) (y0 := (glued[idx]'(by omega)).point)
          h3g hpcs hmIn hfpSz (hfsLt idx (by omega)) rfl
          (by dsimp only; rw [mw_ne (show H4MemLayout.i0 ≠ H4MemLayout.pwAcc by decide), hi0N]; exact hj10)
          (by dsimp only; rw [mw_ne (show H4MemLayout.i0 ≠ H4MemLayout.pwAcc by decide), hi0N]; exact hy10)
          (by dsimp only; rw [mw_eq, hkpL _ ⟨by decide, by decide, by decide⟩, hone])
          (fun k hk => by dsimp only; rw [mw_ne (by unfold H4MemLayout.allAlphas H4MemLayout.pwAcc; omega),
            hkpL _ ⟨by unfold H4MemLayout.allAlphas H4MemLayout.i0; omega, by unfold H4MemLayout.allAlphas H4MemLayout.pwAcc; omega,
              by unfold H4MemLayout.allAlphas H4MemLayout.twAcc; omega⟩, hfp k hk]) hr10
      -- `92..97`: `twAcc += gluedCoeff[idx] * pwAcc; i0 += 1; jmp b+76`
      obtain ⟨_, f12, hf12, hr12⟩ := elim_loadA0_abs (by rw [hst11]; ps_at h3g.hTwMle, 23) (gl_lt_order_of_le_65536 (by decide)) hr11
      have hi0_11 : (s11.mem H4MemLayout.i0).c0 = Goldilocks.ofNat idx := by
        rw [hkp11 _ (by decide)]; dsimp only; rw [mw_ne (by decide), hi0L]
      have hi0N_11 : (s11.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0_11]; exact gl_toNat_ofNat_lt (by have := hgl.1; unfold H4MemLayout.maxGlued Goldilocks.order at *; omega)
      obtain ⟨_, f13, hf13, hr13⟩ := elim_loadE_idx (by ps_at h3g.hTwMle, 24)
        (by dsimp only; rw [hi0N_11]; have := hgl.1; unfold H4MemLayout.gluedCoeff H4MemLayout.maxGlued Goldilocks.order at *; omega) hr12
      dsimp only at hr13
      obtain ⟨_, f14, hf14, hr14⟩ := elim_mulMem_abs (by ps_at h3g.hTwMle, 25) (gl_lt_order_of_le_65536 (by decide)) hr13; dsimp only at hr14
      obtain ⟨_, f15, hf15, hr15⟩ := elim_addMem_abs (by ps_at h3g.hTwMle, 26) (gl_lt_order_of_le_65536 (by decide)) hr14; dsimp only at hr15
      obtain ⟨_, f16, hf16, hr16⟩ := elim_storeE_abs (by ps_at h3g.hTwMle, 27) (gl_lt_order_of_le_65536 (by decide)) hr15; dsimp only at hr16
      obtain ⟨_, f17, hf17, hr17⟩ := elim_storeA0_abs (by ps_at h3g.hTwMle, 28) (gl_lt_order_of_le_65536 (by decide)) hr16; dsimp only at hr17
      obtain ⟨sN, hsN, hr17⟩ : ∃ sN, sN = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f17 sN = some true := ⟨_, rfl, hr17⟩
      have hkeepN : MemKept sL.mem sN.mem keep := fun a ha => by
        rw [hsN]; dsimp only; rw [mw_ne ha.1, mw_ne ha.2.2, hkp11 a ha.2.1]; dsimp only; rw [mw_ne ha.2.1]
      have htwN : sN.mem H4MemLayout.twAcc =
          accL.add ((glued[idx]!).scalar.mul (univariateWeightEval (glued[idx]!).point
            (fullPoint.extract (glued[idx]!).foldStart fullPoint.size))) := by
        rw [hsN]; dsimp only; rw [mw_ne (by decide), mw_eq, hi0N_11, hpw11,
          hkp11 H4MemLayout.twAcc (by decide),
          hkp11 (H4MemLayout.gluedCoeff + idx) (by unfold H4MemLayout.gluedCoeff H4MemLayout.pwAcc; omega)]
        dsimp only; rw [mw_ne (show H4MemLayout.twAcc ≠ H4MemLayout.pwAcc by decide), htwL,
          mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.pwAcc; omega),
          hkpL _ ⟨by unfold H4MemLayout.gluedCoeff H4MemLayout.i0; omega, by unfold H4MemLayout.gluedCoeff H4MemLayout.pwAcc; omega,
            by unfold H4MemLayout.gluedCoeff H4MemLayout.twAcc; omega⟩, hglIdx.1, getElem!_pos glued idx (by omega)]
        apply toModel_injective; simp only [ext5_toModel_add, ext5_toModel_mul]; ring
      obtain ⟨fF, sF, hfF, hstepF, hstF, htwF, hkpF, hrF⟩ :=
        ih (by omega) (by rw [hsN])
          (by rw [hsN]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hi0_11, gl_ofNat_add, show idx + 1 = glued.size - r by omega])
          htwN (fun a ha => by rw [hkeepN a ha, hkpL a ha]) hr17
      refine ⟨fF, sF,
        by have h10 : f10 < fL := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10; omega
           clear * - h10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hfF; omega,
        by rw [hsN] at hstepF; clear * - hstep11 hstepF; dsimp only at *; omega, hstF,
        by rw [List.range'_succ, List.foldl_cons, show idx + 1 = glued.size - r by omega]; exact htwF,
        fun a ha => by rw [hkpF a ha, hkeepN a ha], hrF⟩
  obtain ⟨fF, sF, hfF, hstepF, hstF, htwF, hkpF, hrF⟩ :=
    hloop glued.size (le_refl _) hst (by simpa using hi0) htw (fun _ _ => rfl) hrun
  rw [Nat.sub_self] at htwF
  exact ⟨sF.mem H4MemLayout.twAcc, fF, sF, hfF, hstepF, hstF,
    by rw [evalGluedWeight_eq_foldl fullPoint glued baseW (fun i hi => by have := hfsLt i hi; omega), ← htwF],
    rfl, hkpF, hrF⟩

/-- `mle_inner` (`b + 105 → b + 119`): folds `residual[0 .. 2 * half)` into `residual[0 .. half)` at challenge `α`. -/
private theorem phase3g_mleInner {sp : ScheduleParams} {pcs : SubPc} {half fuel : Nat}
    {cur : Array GoldilocksExt5} {α : GoldilocksExt5} {s : FsmState}
    (h3g : Phase3gSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hhPos : 0 < half) (hhLe : 2 * half ≤ H4MemLayout.maxResidual) (hcurSz : cur.size = 2 * half)
    (hst : s.st = pcs.phase3g + 105)
    (hy : s.y = α) (hidx : s.idx = Goldilocks.ofNat 0)
    (hi2 : (s.mem H4MemLayout.i2).c0 = Goldilocks.ofNat half)
    (hres : MemHasExt5Array s.mem H4MemLayout.residual cur)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3g + 119 ∧
      MemHasExt5Array s'.mem H4MemLayout.residual (mleFoldStepArr cur α) ∧
      MemKept s.mem s'.mem (fun a => ¬(H4MemLayout.residual ≤ a ∧ a < H4MemLayout.residual + half)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have h3gLt : pcs.phase3g + 132 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ half) {fL : Nat} {sL : FsmState},
      sL.st = pcs.phase3g + 105 → sL.y = α → sL.idx = Goldilocks.ofNat (half - rem) →
      (∀ k < half - rem, sL.mem (H4MemLayout.residual + k) = foldPair α cur[2 * k]! cur[2 * k + 1]!) →
      (∀ k, 2 * (half - rem) ≤ k → k < 2 * half → sL.mem (H4MemLayout.residual + k) = cur[k]!) →
      MemKept s.mem sL.mem (fun a => ¬(H4MemLayout.residual ≤ a ∧ a < H4MemLayout.residual + (half - rem))) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ fF sF, fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3g + 119 ∧
        MemHasExt5Array sF.mem H4MemLayout.residual (mleFoldStepArr cur α) ∧
        MemKept sL.mem sF.mem (fun a => ¬(H4MemLayout.residual + (half - rem) ≤ a ∧ a < H4MemLayout.residual + half)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL hstL _ hidxL hlo _ hkpL hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h3g.hTwMle, 36) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_regLin (by ps_at h3g.hTwMle, 37) (by decide) hr1
      simp only [fsmRegSel, regIdx] at hr2
      have hhi2L : (sL.mem H4MemLayout.i2).c0 = Goldilocks.ofNat half := by
        rw [hkpL _ (by unfold H4MemLayout.i2 H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega), hi2]
      have hd0 : ((sL.mem H4MemLayout.i2).c0.add (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat pNeg1).mul sL.idx) = Goldilocks.ofNat 0 := by
        rw [hhi2L, hidxL, Nat.sub_zero]
        apply toZMod_injective
        simp only [gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat, show (Goldilocks.ofNat pNeg1).toZMod = -1 from gl_toZMod_negOne]
        ring
      obtain ⟨f3, hf3, hr3⟩ := elim_brEq_taken (by ps_at h3g.hTwMle, 38) (by omega) (by dsimp only; exact hd0) hr2; dsimp only at hr3
      obtain ⟨s3, hs3, hr3⟩ : ∃ s3, s3 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f3 s3 = some true := ⟨_, rfl, hr3⟩
      refine ⟨f3, s3, by omega, by rw [hs3]; dsimp only; omega, by rw [hs3], fun k hk => ?_, fun _ _ => by rw [hs3], hr3⟩
      rw [hs3]; dsimp only; simp only [mleFoldStepArr, Array.size_ofFn] at hk
      simp only [mleFoldStepArr, Array.getElem_ofFn]; exact hlo k (by omega)
    | succ r ih =>
      intro hrle fL sL hstL hyL hidxL hlo hhi hkpL hrL
      set k0 := half - (r + 1)
      have hhi2L : (sL.mem H4MemLayout.i2).c0 = Goldilocks.ofNat half := by
        rw [hkpL _ (by unfold H4MemLayout.i2 H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega), hi2]
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h3g.hTwMle, 36) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_regLin (by ps_at h3g.hTwMle, 37) (by decide) hr1
      simp only [fsmRegSel, regIdx] at hr2
      have hdNe : ((sL.mem H4MemLayout.i2).c0.add (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat pNeg1).mul sL.idx) ≠ Goldilocks.ofNat 0 := by
        rw [hhi2L, hidxL]
        intro heq
        have h1 := congrArg Goldilocks.toZMod heq
        simp only [gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat,
          show (Goldilocks.ofNat pNeg1).toZMod = -1 from gl_toZMod_negOne, Nat.cast_zero, add_zero] at h1
        have h2 : ((half : Nat) : ZMod Goldilocks.order) = ((k0 : Nat) : ZMod Goldilocks.order) := by
          linear_combination h1
        have hne : Goldilocks.ofNat half ≠ Goldilocks.ofNat k0 :=
          gl_ofNat_ne_of_ne (by unfold H4MemLayout.maxResidual Goldilocks.order at *; omega)
            (by unfold H4MemLayout.maxResidual Goldilocks.order at *; omega) (by omega)
        exact hne (toZMod_injective (by rw [toZMod_ofNat, toZMod_ofNat]; exact h2))
      obtain ⟨f3, hf3, hr3⟩ := elim_brEq_notTaken (by ps_at h3g.hTwMle, 38) (by omega) (by dsimp only; exact hdNe) hr2
      obtain ⟨f4, hf4, hr4⟩ := elim_copyReg (by ps_at h3g.hMleC1, 0) (by ps_at h3g.hMleC1, 1) (Or.inl rfl) hr3
      simp only [fsmRegSel, regIdx] at hr4
      obtain ⟨f5, hf5, hr5⟩ := elim_regLin (by ps_at h3g.hMleB, 0) (by decide) hr4
      simp only [fsmRegSel, regIdx] at hr5
      have ha2k : ((sL.idx.add (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat 1).mul sL.idx)) = Goldilocks.ofNat (2 * k0) := by
        apply toZMod_injective
        simp only [hidxL, gl_toZMod_add, gl_toZMod_mul, toZMod_ofNat]
        push_cast; ring
      have ha2kN : ((sL.idx.add (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat 1).mul sL.idx)).toNat = 2 * k0 := by
        rw [ha2k]; exact gl_toNat_ofNat_lt (by unfold H4MemLayout.maxResidual Goldilocks.order at *; omega)
      obtain ⟨_, f6, hf6, hr6⟩ := elim_loadE_idx (by ps_at h3g.hMleB, 1)
        (by dsimp only; rw [ha2kN]; unfold H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.maxResidual Goldilocks.order at *; omega) hr5; dsimp only at hr6
      obtain ⟨f7, hf7, hr7⟩ := elim_addA0 (by ps_at h3g.hMleB, 2) hr6; dsimp only at hr7
      have ha2k1N : (((sL.idx.add (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat 1).mul sL.idx)).add (Goldilocks.ofNat 1)).toNat = 2 * k0 + 1 := by
        rw [ha2k, gl_ofNat_add]; exact gl_toNat_ofNat_lt (by unfold H4MemLayout.maxResidual Goldilocks.order at *; omega)
      obtain ⟨_, f8, hf8, hr8⟩ := elim_foldPair (by ps_at h3g.hMleB, 3)
        (by dsimp only; rw [ha2k1N]; unfold H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.maxResidual Goldilocks.order at *; omega) hr7; dsimp only at hr8
      obtain ⟨f9, hf9, hr9⟩ := elim_copyReg (by ps_at h3g.hMleC2, 0) (by ps_at h3g.hMleC2, 1) (Or.inl rfl) hr8
      simp only [fsmRegSel, regIdx] at hr9
      have hk0N : sL.idx.toNat = k0 := by rw [hidxL]; exact gl_toNat_ofNat_lt (by unfold H4MemLayout.maxResidual Goldilocks.order at *; omega)
      obtain ⟨_, f10, hf10, hr10⟩ := elim_storeE_idx (by ps_at h3g.hMleSt, 0)
        (by dsimp only; rw [hk0N]; unfold H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.maxResidual Goldilocks.order at *; omega) hr9; dsimp only at hr10
      obtain ⟨f11, hf11, hr11⟩ := elim_addA0 (by ps_at h3g.hMleSt, 1) hr10; dsimp only at hr11
      obtain ⟨f12, hf12, hr12⟩ := elim_movIdx (by ps_at h3g.hMleSt, 2) hr11; dsimp only at hr12
      obtain ⟨sN, hsN, hr12⟩ : ∃ sN, sN = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f12 sN = some true := ⟨_, rfl, hr12⟩
      obtain ⟨fF, sF, hfF, hstepF, hstF, hresF, hkpF, hrF⟩ :=
        ih (by omega) (by rw [hsN]) (by rw [hsN]; exact hyL)
          (by rw [hsN]; dsimp only; rw [hidxL, gl_ofNat_add, show k0 + 1 = half - r by omega])
          (fun k hk => by
            rw [hsN]; dsimp only; rw [hk0N]
            by_cases hkeq : k = k0
            · subst hkeq; rw [mw_eq, hyL, ha2kN, ha2k1N, hhi (2 * k0) (by omega) (by omega), hhi (2 * k0 + 1) (by omega) (by omega)]
            · rw [mw_ne (by omega)]; exact hlo k (by omega))
          (fun k hk1 hk2 => by
            rw [hsN]; dsimp only; rw [hk0N, mw_ne (by omega)]; exact hhi k (by omega) hk2)
          (fun a ha => by
            rw [hsN]; dsimp only; rw [hk0N, mw_ne (by intro h; exact ha ⟨by omega, by omega⟩)]
            exact hkpL a (fun h => ha ⟨h.1, by omega⟩)) hr12
      refine ⟨fF, sF, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hfF; omega,
        by rw [hsN] at hstepF; dsimp only at hstepF; omega, hstF, hresF,
        fun a ha => by
          rw [hkpF a (fun h => ha ⟨by omega, h.2⟩), hsN]; dsimp only
          rw [hk0N, mw_ne (by intro h; exact ha ⟨by omega, by omega⟩)], hrF⟩
  simpa only [Nat.sub_self, Nat.add_zero] using hloop half (le_refl _) hst hy (by simpa using hidx) (fun _ h => by omega)
    (fun k _ hk => by rw [hres k (by omega), getElem!_pos cur k (by omega)]) (fun _ _ => rfl) hrun

/-- `mle_outer` (`b + 100 → b + 126`): runs `sp.fln` folding steps on `residual` along `tail`,
leaving `residual[0] = mleEval residual0 tail`. -/
private theorem phase3g_mleOuter {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {residual0 tail : Array GoldilocksExt5} {s : FsmState}
    (h3g : Phase3gSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hflnPos : 0 < sp.fln) (hflnLe : sp.tailStart + sp.fln ≤ 32)
    (hresLe : 2 ^ sp.fln ≤ H4MemLayout.maxResidual)
    (hresSz : residual0.size = 2 ^ sp.fln) (htailSz : tail.size = sp.fln)
    (htailIn : ∀ j (hj : j < sp.fln), s.mem (H4MemLayout.allAlphas + sp.tailStart + j) = tail[j]'(by omega))
    (hst : s.st = pcs.phase3g + 100)
    (hi1 : (s.mem H4MemLayout.i1).c0 = Goldilocks.ofNat 0)
    (hi2 : (s.mem H4MemLayout.i2).c0 = Goldilocks.ofNat (2 ^ (sp.fln - 1)))
    (hres : MemHasExt5Array s.mem H4MemLayout.residual residual0)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ resEval f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3g + 126 ∧
      mleEval residual0 tail = some resEval ∧
      s'.mem H4MemLayout.residual = resEval ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧
        ¬(H4MemLayout.residual ≤ a ∧ a < H4MemLayout.residual + 2 ^ sp.fln)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have h3gLt : pcs.phase3g + 132 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  let keep : Nat → Prop := fun a => a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧
    ¬(H4MemLayout.residual ≤ a ∧ a < H4MemLayout.residual + 2 ^ sp.fln)
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ sp.fln) {fL : Nat} {sL : FsmState} {cur : Array GoldilocksExt5},
      sL.st = pcs.phase3g + 100 →
      cur.size = 2 ^ rem →
      (sL.mem H4MemLayout.i1).c0 = Goldilocks.ofNat (sp.fln - rem) →
      (sL.mem H4MemLayout.i2).c0 = Goldilocks.ofNat (if rem = 0 then 0 else 2 ^ (rem - 1)) →
      MemHasExt5Array sL.mem H4MemLayout.residual cur →
      MemKept s.mem sL.mem keep →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ fF sF, fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase3g + 126 ∧
        sF.mem H4MemLayout.residual = ((tail.toList.drop (sp.fln - rem)).foldl mleFoldStepArr cur)[0]! ∧
        MemKept sL.mem sF.mem keep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL cur hstL hcurSz hi1L _ hresL _ hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h3g.hTwMle, 31) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at h3g.hTwMle, 32) (by omega)
        (by dsimp only; rw [hi1L, Nat.sub_zero]) hr1; dsimp only at hr2
      obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
      have hdrop : tail.toList.drop (sp.fln - 0) = [] :=
        List.drop_eq_nil_of_le (by rw [Array.length_toList]; omega)
      refine ⟨f2, s2, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2], ?_, fun _ _ => by rw [hs2], hr2⟩
      rw [hs2, hdrop]; dsimp only [List.foldl]
      rw [getElem!_pos cur 0 (by omega)]; exact hresL 0 (by omega)
    | succ r ih =>
      intro hrle fL sL cur hstL hcurSz hi1L hi2L hresL hkpL hrL
      set idx := sp.fln - (r + 1)
      have hi1N : (sL.mem H4MemLayout.i1).c0.toNat = idx := by
        rw [hi1L]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at h3g.hTwMle, 31) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3g.hTwMle, 32) (by omega)
        (by dsimp only; rw [hi1L]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)) hr1
      obtain ⟨_, f3, hf3, hr3⟩ := elim_loadY_idx (by ps_at h3g.hTwMle, 33)
        (by dsimp only; rw [hi1N]; unfold H4MemLayout.allAlphas Goldilocks.order; omega) hr2; dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_setA0 (by ps_at h3g.hTwMle, 34) hr3; dsimp only at hr4
      obtain ⟨f5, hf5, hr5⟩ := elim_movIdx (by ps_at h3g.hTwMle, 35) hr4; dsimp only at hr5
      have hy3 : sL.mem (H4MemLayout.allAlphas + sp.tailStart + (sL.mem H4MemLayout.i1).c0.toNat) = tail[idx]'(by omega) := by
        rw [hi1N, hkpL _ ⟨by unfold H4MemLayout.allAlphas H4MemLayout.i1; omega,
          by unfold H4MemLayout.allAlphas H4MemLayout.i2; omega,
          by unfold H4MemLayout.allAlphas H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega⟩]
        exact htailIn idx (by omega)
      have hh2 : 2 * 2 ^ r ≤ H4MemLayout.maxResidual := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hrle; rw [Nat.pow_succ'] at this; omega
      obtain ⟨s5, hs5, hr5⟩ : ∃ s5, s5 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f5 s5 = some true := ⟨_, rfl, hr5⟩
      obtain ⟨f6, s6, hf6, hstep6, hst6, hres6, hkp6, hr6⟩ :=
        phase3g_mleInner (half := 2 ^ r) (cur := cur) (α := tail[idx]'(by omega)) h3g hpcs
          (Nat.two_pow_pos r) hh2 (by rw [hcurSz, Nat.pow_succ']) (by rw [hs5])
          (by rw [hs5]; exact hy3) (by rw [hs5]) (by rw [hs5]; dsimp only; simpa using hi2L)
          (fun k hk => by rw [hs5]; exact hresL k hk) hr5
      -- `119..125`: `i2 := i2 / 2; i1 += 1; jmp b+100`
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by rw [hst6]; ps_at h3g.hMleSt, 3) (gl_lt_order_of_le_65536 (by decide)) hr6
      obtain ⟨f8, hf8, hr8⟩ := elim_splitBit (by ps_at h3g.hMleSt, 4) hr7; dsimp only at hr8
      obtain ⟨f9, hf9, hr9⟩ := elim_copyReg (by ps_at h3g.hMleC3, 0) (by ps_at h3g.hMleC3, 1) (Or.inr (Or.inr rfl)) hr8
      simp only [fsmRegSel, regA1] at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_storeA0_abs (by ps_at h3g.hMleI2, 0) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_incMem (by ps_at h3g.hMleNxt, 0) (by ps_at h3g.hMleNxt, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr10; dsimp only at hr11
      obtain ⟨sN, hsN, hr11⟩ : ∃ sN, sN = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f11 sN = some true := ⟨_, rfl, hr11⟩
      have hi2_6 : (s6.mem H4MemLayout.i2).c0 = Goldilocks.ofNat (2 ^ r) := by
        rw [hkp6 _ (by unfold H4MemLayout.i2 H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega), hs5]
        simpa using hi2L
      have hi2N : (sN.mem H4MemLayout.i2).c0 = Goldilocks.ofNat (if r = 0 then 0 else 2 ^ (r - 1)) := by
        rw [hsN]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
        rw [hi2_6, gl_toNat_ofNat_lt (by unfold H4MemLayout.maxResidual Goldilocks.order at *; omega),
          show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
        cases r with
        | zero => rfl
        | succ r' => rw [Nat.pow_succ', Nat.mul_div_right _ (by decide)]; simp
      have hkeepN : MemKept sL.mem sN.mem keep := fun a ha => by
        rw [hsN]; dsimp only; rw [mw_ne ha.1, mw_ne ha.2.1,
          hkp6 a (fun h => ha.2.2 ⟨h.1, by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show r ≤ sp.fln by omega); omega⟩), hs5]
      obtain ⟨fF, sF, hfF, hstepF, hstF, hresF, hkpF, hrF⟩ :=
        ih (by omega) (cur := mleFoldStepArr cur (tail[idx]'(by omega))) (by rw [hsN])
          (by rw [mleFoldStepArr_size, hcurSz, Nat.pow_succ', Nat.mul_div_right _ (by decide)])
          (by rw [hsN]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by decide), hkp6 _ (by unfold H4MemLayout.i1 H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega), hs5]
              rw [hi1L, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, show idx + 1 = sp.fln - r by omega])
          hi2N
          (fun k hk => by rw [hsN]; dsimp only
                          rw [mw_ne (by unfold H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.i1; omega),
                            mw_ne (by unfold H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.i2; omega)]; exact hres6 k hk)
          (fun a ha => by rw [hkeepN a ha, hkpL a ha]) hr11
      have hdrop : tail.toList.drop idx = (tail[idx]'(by omega)) :: tail.toList.drop (sp.fln - r) := by
        rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; omega), Array.getElem_toList,
          show idx + 1 = sp.fln - r by omega]
      refine ⟨fF, sF, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hfF; omega,
        by rw [hsN] at hstepF; rw [hs5] at hstep6; clear * - hstep6 hstepF; dsimp only at *; omega, hstF,
        by rw [hdrop, List.foldl_cons]; exact hresF,
        fun a ha => by rw [hkpF a ha, hkeepN a ha], hrF⟩
  obtain ⟨fF, sF, hfF, hstepF, hstF, hresF, hkpF, hrF⟩ :=
    hloop sp.fln (le_refl _) hst hresSz (by simpa using hi1)
      (by simp only [show sp.fln ≠ 0 by omega, ↓reduceIte]; exact hi2) hres (fun _ _ => rfl) hrun
  rw [Nat.sub_self, List.drop_zero] at hresF
  exact ⟨sF.mem H4MemLayout.residual, fF, sF, hfF, hstepF, hstF,
    by rw [mleEval_eq_foldl residual0 tail (by rw [htailSz]; exact hresSz), ← hresF], rfl, hkpF, hrF⟩

/-- **Phase 3g Terminal Tail Specification (`pcs.phase3g + 58 → HaltAccept`):**
Runs the `sp.fln` terminal deg-2 sumcheck rounds, computes `eqEval zWhir fullPoint` +
`evalGluedWeight fullPoint glued eqW`, computes `mleEval residual tail`, and proves
`claimFin = termW.mul resEval`! -/
theorem phase3g_tail_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {ch0 : V7Challenger} {pend0 : ChPend} {cl0 : GoldilocksExt5}
    {zWhir allFolds residual : Array GoldilocksExt5} {glued : Array GluedClaim} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hflnPos : 0 < sp.fln) (hmInEq : sp.tailStart + sp.fln = sp.mIn) (hmInLe : sp.mIn ≤ 32)
    (hresLe : 2 ^ sp.fln ≤ H4MemLayout.maxResidual)
    (hzSz : zWhir.size = sp.mIn) (hafSz : allFolds.size = sp.tailStart) (hresSz : residual.size = 2 ^ sp.fln)
    (hfsLt : ∀ i (hi : i < glued.size), (glued[i]'hi).foldStart < sp.mIn)
    (hst : s.st = pcs.phase3g + 58)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 pend0 s)
    (hgl : GluedMem s.mem glued)
    (hcl : s.mem H4MemLayout.claim = cl0)
    (hallLen : (s.mem H4MemLayout.allAlphasLen).c0 = Goldilocks.ofNat sp.tailStart)
    (hzMem : MemHasExt5Array s.mem H4MemLayout.zWhir zWhir)
    (hafMem : MemHasExt5Array s.mem H4MemLayout.allAlphas allFolds)
    (hresMem : MemHasExt5Array s.mem H4MemLayout.residual residual)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (tailBs : ByteArray) (chFin : V7Challenger) (tail : Array GoldilocksExt5)
      (claimFin eqW termW resEval : GoldilocksExt5),
      tail.size = sp.fln ∧
      (ChStuckOnTape tape ∨
        ∀ (cur : TwoCursor) (rest : ByteArray), HasFrontPrefix cur (tailBs ++ rest) →
          runSumcheckRoundsWith blake2bWhirOracle cur (pend0.apply ch0) cl0 sp.fln =
            some ({ cur with front := cur.front + tailBs.size }, chFin, claimFin, tail) ∧
          HasFrontPrefix { cur with front := cur.front + tailBs.size } rest) ∧
      eqEval zWhir (allFolds ++ tail) = some eqW ∧
      evalGluedWeight (allFolds ++ tail) glued eqW = some termW ∧
      mleEval residual tail = some resEval ∧
      claimFin = termW.mul resEval := by
  have hb := subPc_ofOffset_bounds sp hpcs
  have h3g := peel_phase3g hs.hPhase3g
  have h3gLt : pcs.phase3g + 132 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  -- `b+58`: `i0 := 0`; `b+59..68`: `phase3_scLoop_deg2_append` for `sp.fln` rounds!
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at h3g.hTailI0, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨s1, hs1, hr1⟩ : ∃ s1, s1 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f1 s1 = some true := ⟨_, rfl, hr1⟩
  obtain ⟨tailBs, chFin, tail, claimFin, f2, s2, htailSz, hf2, hstep2, hst2, hscSpec, _, hfpMem, hcl2, _, hf2', hkp2, hr2⟩ :=
    phase3_scLoop_deg2_append (bLoop := pcs.phase3g + 59) (n := sp.fln) (allLen0 := sp.tailStart)
      (cl0 := cl0) hs hpcs h3g.hTailSc (by omega) (by omega) hafSz (by omega) (by rw [hs1])
      (coreFrame_of_ge_bitrev hf
        (b2NextHOk_preserved hf.hnext (by rw [hs1]; dsimp only; omega) (by rw [hs1]; dsimp only; rw [mw_ne (by decide)]))
        (fun a ha => by rw [hs1]; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega)])
        (fun a ha => by rw [hs1]; dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega)]))
      (chMemInv_mem_congr_core hch (by rw [hs1]; dsimp only; omega)
        (fun a ha => by rw [hs1]; dsimp only; have := chCoreAddr_bounds ha; rw [mw_ne (by unfold H4MemLayout.i0; omega)]))
      (by rw [hs1]; dsimp only; rw [mw_eq]; rfl)
      (by rw [hs1]; dsimp only; rw [mw_ne (by decide), hallLen])
      (by rw [hs1]; dsimp only; rw [mw_ne (by decide), hcl])
      (fun k hk => by rw [hs1]; dsimp only; rw [mw_ne (by unfold H4MemLayout.allAlphas H4MemLayout.i0; omega)]; exact hafMem k hk)
      hr1
  have hkeep2_ge : ∀ a, H4MemLayout.zWhir ≤ a → ¬(H4MemLayout.allAlphas ≤ a ∧ a < H4MemLayout.allAlphas + 32) →
      s2.mem a = s.mem a := fun a hge hnotA => by
    rw [hkp2 a ⟨chUnchanged_ge_616 (by unfold H4MemLayout.zWhir at *; omega),
      by unfold H4MemLayout.zWhir H4MemLayout.raL0 at *; omega, by unfold H4MemLayout.zWhir H4MemLayout.raL1 at *; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.raL2 at *; omega, by unfold H4MemLayout.zWhir H4MemLayout.arg0 at *; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.arg1 at *; omega, by unfold H4MemLayout.zWhir H4MemLayout.arg2 at *; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.ret0 at *; omega, by unfold H4MemLayout.zWhir H4MemLayout.tmpSt at *; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.claim at *; omega, by unfold H4MemLayout.zWhir H4MemLayout.i0 at *; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.allAlphasLen at *; omega, by unfold H4MemLayout.zWhir H4MemLayout.t5 at *; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.t6 at *; omega, by unfold H4MemLayout.zWhir H4MemLayout.t7 at *; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.subI0 at *; omega, by unfold H4MemLayout.zWhir H4MemLayout.subI2 at *; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.subT0 at *; omega, by unfold H4MemLayout.zWhir H4MemLayout.subT1 at *; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.subT2 at *; omega, by unfold H4MemLayout.zWhir H4MemLayout.scCoeffs at *; omega,
      hnotA⟩, hs1]; dsimp only; rw [mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.i0 at *; omega)]
  set fullPoint := allFolds ++ tail
  have hfpSz : fullPoint.size = sp.mIn := by simp [fullPoint, hafSz, htailSz, hmInEq]
  -- `b+69..75`: `eqEval zWhir allAlphas sp.mIn; twAcc := ret0; i0 := 0`
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by rw [hst2]; ps_at h3g.hTwMle, 0) (gl_lt_order_of_le_65536 (by decide)) hr2
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at h3g.hTwMle, 1) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at h3g.hTwMle, 2) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by ps_at h3g.hTwMle, 3) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
  have hnot4_2 : ∀ a, a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg2 → a ≠ H4MemLayout.raL0 →
      ∀ v1 v2 v3 v4, memWrite (memWrite (memWrite (memWrite s2.mem H4MemLayout.arg0 v1) H4MemLayout.arg1 v2)
        H4MemLayout.arg2 v3) H4MemLayout.raL0 v4 a = s2.mem a := fun a h1 h2 h3 h4 _ _ _ _ => by
    rw [mw_ne h4, mw_ne h3, mw_ne h2, mw_ne h1]
  obtain ⟨f7, s7, hf7, hstep7, hst7, heq7, hkp7, hr7⟩ :=
    sub_eqEval_spec (baseX := H4MemLayout.zWhir) (baseY := H4MemLayout.allAlphas) (n := sp.mIn)
      (xs := zWhir) (ys := fullPoint) hs.hEqEval rfl
      (by dsimp only; rw [hnot4_2 _ (by decide) (by decide) (by decide) (by decide)]; exact startupConstsMem_constOne hf2'.hsc)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq]) hzSz hfpSz
      (by unfold H4MemLayout.zWhir Goldilocks.order; omega) (by unfold H4MemLayout.allAlphas Goldilocks.order; omega)
      (fun k hk => by dsimp only; rw [hnot4_2 _ (by unfold H4MemLayout.zWhir H4MemLayout.arg0; omega)
          (by unfold H4MemLayout.zWhir H4MemLayout.arg1; omega) (by unfold H4MemLayout.zWhir H4MemLayout.arg2; omega)
          (by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega),
        hkeep2_ge _ (by omega) (by unfold H4MemLayout.zWhir H4MemLayout.allAlphas; omega), hzMem k hk])
      (fun k hk => by dsimp only; rw [hnot4_2 _ (by unfold H4MemLayout.allAlphas H4MemLayout.arg0; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.arg1; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.arg2; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.raL0; omega), hfpMem k hk])
      (fun k _ => ⟨by unfold H4MemLayout.zWhir H4MemLayout.ret0; omega, by unfold H4MemLayout.zWhir H4MemLayout.subI0; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.subT0; omega, by unfold H4MemLayout.zWhir H4MemLayout.subT1; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.subT2; omega⟩)
      (fun k _ => ⟨by unfold H4MemLayout.allAlphas H4MemLayout.ret0; omega, by unfold H4MemLayout.allAlphas H4MemLayout.subI0; omega,
        by unfold H4MemLayout.allAlphas H4MemLayout.subT0; omega, by unfold H4MemLayout.allAlphas H4MemLayout.subT1; omega,
        by unfold H4MemLayout.allAlphas H4MemLayout.subT2; omega⟩)
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr6
  obtain ⟨_, f8, hf8, hr8⟩ := elim_loadE_abs (by rw [hst7]; ps_at h3g.hTwMle, 4) (gl_lt_order_of_le_65536 (by decide)) hr7
  obtain ⟨_, f9, hf9, hr9⟩ := elim_storeE_abs (by ps_at h3g.hTwMle, 5) (gl_lt_order_of_le_65536 (by decide)) hr8; dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by ps_at h3g.hTwMle, 6) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
  obtain ⟨s10, hs10, hr10⟩ : ∃ s10, s10 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f10 s10 = some true := ⟨_, rfl, hr10⟩
  have hkeep10_2 : ∀ a, a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.twAcc → a ≠ H4MemLayout.ret0 →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg2 → a ≠ H4MemLayout.raL0 →
      s10.mem a = s2.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
    rw [hs10]; dsimp only; rw [mw_ne h1, mw_ne h2, hkp7 a ⟨h3, h4, h5, h6, h7⟩]
    dsimp only; exact hnot4_2 a h8 h9 h10 h11 _ _ _ _
  -- `b+76..97`: `phase3g_twLoop` → `evalGluedWeight fullPoint glued eqW = some termW`!
  obtain ⟨termW, f11, s11, hf11, hstep11, hst11, hglW, htw11, hkp11, hr11⟩ :=
    phase3g_twLoop (fullPoint := fullPoint) (glued := glued) (baseW := s7.mem H4MemLayout.ret0)
      h3g hpcs hmInLe hfpSz hfsLt (by rw [hs10])
      (by rw [hkeep10_2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)]; exact startupConstsMem_constOne hf2'.hsc)
      (by rw [hs10]; dsimp only; rw [mw_eq]; rfl)
      (by rw [hs10]; dsimp only; rw [mw_ne (by decide), mw_eq])
      (fun k hk => by rw [hkeep10_2 _ (by unfold H4MemLayout.allAlphas H4MemLayout.i0; omega)
        (by unfold H4MemLayout.allAlphas H4MemLayout.twAcc; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.ret0; omega)
        (by unfold H4MemLayout.allAlphas H4MemLayout.subI0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.subT0; omega)
        (by unfold H4MemLayout.allAlphas H4MemLayout.subT1; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.subT2; omega)
        (by unfold H4MemLayout.allAlphas H4MemLayout.arg0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.arg1; omega)
        (by unfold H4MemLayout.allAlphas H4MemLayout.arg2; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.raL0; omega),
        hfpMem k hk])
      (gluedMem_of_ge_bitrev hgl
        (by rw [hkeep10_2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide),
            hkp2 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide,
              by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
              by decide, by decide, by decide, by decide, by decide, by decide,
              by unfold H4MemLayout.gluedCnt H4MemLayout.scCoeffs; omega,
              by unfold H4MemLayout.gluedCnt H4MemLayout.allAlphas; omega⟩, hs1]
            dsimp only; rw [mw_ne (by decide)])
        (fun a ha => by rw [hkeep10_2 a (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.twAcc at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.subI0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT0 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT1 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.subT2 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega)
          (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega) (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
          hkeep2_ge a (by unfold H4MemLayout.bitrevT0 H4MemLayout.zWhir at *; omega)
            (by unfold H4MemLayout.bitrevT0 H4MemLayout.allAlphas at *; omega)])) hr10
  -- `b+98..125`: `i1 := 0; i2 := 2^(fln - 1); phase3g_mleOuter` → `mleEval residual tail = some resEval`!
  obtain ⟨_, f12, hf12, hr12⟩ := elim_storeImm_abs (by rw [hst11]; ps_at h3g.hTwMle, 29) (gl_lt_order_of_le_65536 (by decide)) hr11
  obtain ⟨_, f13, hf13, hr13⟩ := elim_storeImm_abs (by ps_at h3g.hTwMle, 30) (gl_lt_order_of_le_65536 (by decide)) hr12; dsimp only at hr13
  obtain ⟨s13, hs13, hr13⟩ : ∃ s13, s13 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f13 s13 = some true := ⟨_, rfl, hr13⟩
  have hkeep13_2 : ∀ a, a ≠ H4MemLayout.i2 → a ≠ H4MemLayout.i1 → a ≠ H4MemLayout.i0 →
      a ≠ H4MemLayout.pwAcc → a ≠ H4MemLayout.twAcc → a ≠ H4MemLayout.ret0 →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg2 → a ≠ H4MemLayout.raL0 →
      s13.mem a = s2.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
    rw [hs13]; dsimp only; rw [mw_ne h1, mw_ne h2, hkp11 a ⟨h3, h4, h5⟩]
    exact hkeep10_2 a h3 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have hresEq : H4MemLayout.residual = 2956 := by decide
  obtain ⟨resEval, f14, s14, hf14, hstep14, hst14, hmle14, hres14, hkp14, hr14⟩ :=
    phase3g_mleOuter (residual0 := residual) (tail := tail) h3g hpcs
      hflnPos (by omega) hresLe hresSz htailSz
      (fun j hj => by
        rw [hkeep13_2 _ (by unfold H4MemLayout.allAlphas H4MemLayout.i2; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.i1; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.i0; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.pwAcc; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.twAcc; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.ret0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.subI0; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.subT0; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.subT1; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.subT2; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.arg0; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.arg1; omega) (by unfold H4MemLayout.allAlphas H4MemLayout.arg2; omega)
          (by unfold H4MemLayout.allAlphas H4MemLayout.raL0; omega),
          Nat.add_assoc, hfpMem (sp.tailStart + j) (by omega),
          Array.getElem_append_right (by omega)]
        simp only [show sp.tailStart + j - allFolds.size = j by omega])
      (by rw [hs13]) (by rw [hs13]; dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
      (by rw [hs13]; dsimp only; rw [mw_eq]; rfl)
      (fun k hk => by
        rw [hkeep13_2 _ (by unfold H4MemLayout.i2; omega)
          (by unfold H4MemLayout.i1; omega) (by unfold H4MemLayout.i0; omega)
          (by unfold H4MemLayout.pwAcc; omega) (by unfold H4MemLayout.twAcc; omega)
          (by unfold H4MemLayout.ret0; omega) (by unfold H4MemLayout.subI0; omega)
          (by unfold H4MemLayout.subT0; omega) (by unfold H4MemLayout.subT1; omega)
          (by unfold H4MemLayout.subT2; omega) (by unfold H4MemLayout.arg0; omega)
          (by unfold H4MemLayout.arg1; omega) (by unfold H4MemLayout.arg2; omega)
          (by unfold H4MemLayout.raL0; omega),
          hkeep2_ge _ (by unfold H4MemLayout.zWhir; omega)
            (by unfold H4MemLayout.allAlphas; omega),
          hresMem k hk]) hr13
  -- `b+126..129`: `twAcc * residual[0] - claim = 0`!
  obtain ⟨_, f15, hf15, hr15⟩ := elim_loadE_abs (by rw [hst14]; ps_at h3g.hAccept, 0) (gl_lt_order_of_le_65536 (by decide)) hr14
  obtain ⟨_, f16, hf16, hr16⟩ := elim_mulMem_abs (by ps_at h3g.hAccept, 1) (gl_lt_order_of_le_65536 (by decide)) hr15; dsimp only at hr16
  obtain ⟨_, f17, hf17, hr17⟩ := elim_subMem_abs (by ps_at h3g.hAccept, 2) (gl_lt_order_of_le_65536 (by decide)) hr16; dsimp only at hr17
  obtain ⟨heq0, _, _, _⟩ := elim_assertE0 (by ps_at h3g.hAccept, 3) hr17; dsimp only at heq0
  have htw14 : s14.mem H4MemLayout.twAcc = termW := by
    rw [hkp14 _ ⟨by decide, by decide, by unfold H4MemLayout.twAcc H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega⟩,
      hs13]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), htw11]
  have hcl14 : s14.mem H4MemLayout.claim = claimFin := by
    rw [hkp14 _ ⟨by decide, by decide, by unfold H4MemLayout.claim H4MemLayout.residual H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega⟩,
      hkeep13_2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcl2]
  rw [htw14, hres14, hcl14] at heq0
  have hclEq : claimFin = termW.mul resEval := (ext5_eq_of_sub_eq_zero heq0).symm
  have hflnNe0 : (sp.fln == 0) = false := beq_false_of_ne (by omega)
  refine ⟨tailBs, chFin, tail, claimFin, s7.mem H4MemLayout.ret0, termW, resEval, htailSz, ?_, heq7, hglW, hmle14, hclEq⟩
  rcases hscSpec with hst | hsc
  · exact Or.inl hst
  · right; intro cur rest hfr
    have h := hsc cur rest hfr
    simp only [hflnNe0, Bool.false_eq_true, ↓reduceIte, ChPend.apply] at h
    exact h

end Phase3gFsm

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
