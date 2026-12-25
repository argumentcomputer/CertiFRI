import CryptixProofs.CertiFRI.P3.PowProgram

/-!
# The opening prover's transcript as a routine

The honest tensor-batched opening prover (`Exec/HonestTensor/Prover.lean`), from the state after
`ζ`: it absorbs the claimed values, samples the tensor schedule, runs the folding rounds (commit,
search a witness at `commitPowBits`, sample the folding challenge), absorbs the final message and
searches the last witness at `queryPowBits`. `friProg` is this transcript as a routine (`Pw`).

* `runH_progT`, `runH_progM`: run with any challenger and search, the routine (`progT` for binary
  folding, `progM` for the canonical variable-arity schedule) returns `true` exactly when the
  witnesses of the honest prover's run pass (`honestChallengesTensor … .powOk`,
  `honestChallengesTensorMulti … .powOk`).
* `pcsProg`: the routine of the opening prover of the pinned verifier (`tensorPcsProve`) on the
  given claims; `tensorPowOk_of_runH`: if it returns `true`, the condition `tensorPowOk` of
  `tensorPcsProverPow` holds.
* `eW_rd_pcsProg_le`, `qb_pcsProg`: its cost (`friCost`) and its number of transcript queries
  (`friQueries`), functions of the shape of the claims.
-/

namespace Cryptix.CertiFRI.P3.PowProgram

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Oracle
  HonestRunOracle HonestRunBound HonestRunIdeal HonestRunC GoldilocksExt3 Pw

variable {α : Type}

/-! ## The pieces -/

/-- Sample `n` extension elements, then continue with them, first to last. -/
def sampleManyP : ℕ → (List GoldilocksExt3 → Pw α) → Pw α
  | 0, k => k []
  | n + 1, k => .sample fun r => sampleManyP n fun rs => k (r :: rs)

/-- `m` folding rounds from round `i`, holding the folding challenges `betas`: absorb the
commitment of the round, search a witness at `cb`, sample the folding challenge; then `fin`. -/
def roundsP (cb : ℕ) (commitOf : Array GoldilocksExt3 → ℕ → Digest)
    (fin : Array GoldilocksExt3 → Pw α) : ℕ → ℕ → Array GoldilocksExt3 → Pw α
  | 0, _, betas => fin betas
  | m + 1, i, betas => .absorb [.digest (commitOf betas i)]
      (.grind cb (.sample fun b => roundsP cb commitOf fin m (i + 1) (betas.push b)))

/-- The tensor schedule of the sampled column and opening challenges. -/
def schedOf (maxW maxO : ℕ) (cs os : List GoldilocksExt3) : TensorSchedule GoldilocksExt3 where
  colChallenges := cs.toArray
  openChallenges := os.toArray
  colWeights := tensorWeights cs.toArray maxW
  openWeights := tensorWeights os.toArray maxO

/-- **The transcript of the opening prover**: absorb the claimed values `vals`, sample the
schedule, run `n` folding rounds at difficulty `cb`, absorb the final message, search the last
witness at difficulty `qb`. -/
def friProg (vals : List Obs) (maxW maxO n cb qb : ℕ)
    (commitOf : TensorSchedule GoldilocksExt3 → Array GoldilocksExt3 → ℕ → Digest)
    (finMsg : TensorSchedule GoldilocksExt3 → Array GoldilocksExt3 → List Obs) : Pw Unit :=
  .absorb vals (sampleManyP (tensorNumChallenges maxW) fun cs =>
    sampleManyP (tensorNumChallenges maxO) fun os =>
      roundsP cb (commitOf (schedOf maxW maxO cs os))
        (fun betas => .absorb (finMsg (schedOf maxW maxO cs os) betas) (.grind qb (.done ())))
        n 0 #[])

/-! ## Runs -/

section Runs

variable (chal : Challenger ChallengerState Goldilocks GoldilocksExt3 Digest)
  (g : ChallengerState → ℕ → Goldilocks)

theorem runH_sampleManyP : ∀ (n : ℕ) (k : List GoldilocksExt3 → Pw α) (s : ChallengerState),
    runH chal g (sampleManyP n k) s =
      runH chal g (k (sampleExtMany chal n s).1) (sampleExtMany chal n s).2
  | 0, _, _ => rfl
  | n + 1, k, s => by
    rw [sampleManyP, runH, runH_sampleManyP n]
    rfl

/-- **The folding rounds of the routine are those of the honest prover**: from the prover after
round `i`, `m` rounds of the routine end where the prover is after round `i + m`, and every
witness of the routine passes when every witness of the prover passes. -/
theorem runH_roundsP (params : FriParams) (commitOf : Array GoldilocksExt3 → ℕ → Digest)
    (fin : Array GoldilocksExt3 → Pw α) (s0 : ChallengerState) :
    ∀ m i,
      (runH chal g (roundsP params.commitPowBits commitOf fin m i
          (HonestTensor.run params chal g commitOf s0 i).betas)
          (HonestTensor.run params chal g commitOf s0 i).state).1 =
        (runH chal g (fin (HonestTensor.run params chal g commitOf s0 (i + m)).betas)
          (HonestTensor.run params chal g commitOf s0 (i + m)).state).1 ∧
      (runH chal g (roundsP params.commitPowBits commitOf fin m i
          (HonestTensor.run params chal g commitOf s0 i).betas)
          (HonestTensor.run params chal g commitOf s0 i).state).2.1 =
        (runH chal g (fin (HonestTensor.run params chal g commitOf s0 (i + m)).betas)
          (HonestTensor.run params chal g commitOf s0 (i + m)).state).2.1 ∧
      ((HonestTensor.run params chal g commitOf s0 i).powOk &&
          (runH chal g (roundsP params.commitPowBits commitOf fin m i
            (HonestTensor.run params chal g commitOf s0 i).betas)
            (HonestTensor.run params chal g commitOf s0 i).state).2.2) =
        ((HonestTensor.run params chal g commitOf s0 (i + m)).powOk &&
          (runH chal g (fin (HonestTensor.run params chal g commitOf s0 (i + m)).betas)
            (HonestTensor.run params chal g commitOf s0 (i + m)).state).2.2)
  | 0, i => ⟨rfl, rfl, rfl⟩
  | m + 1, i => by
    obtain ⟨h1, h2, h3⟩ := runH_roundsP params commitOf fin s0 m (i + 1)
    rw [show i + (m + 1) = i + 1 + m by omega]
    refine ⟨h1, h2, ?_⟩
    rw [← h3]
    simp only [roundsP, runH]
    show _ = (((HonestTensor.run params chal g commitOf s0 i).powOk && _) && _)
    rw [Bool.and_assoc]
    rfl

end Runs

/-! ## The honest prover -/

section Honest

variable {K : Type} [Field K] (m : FieldModel Goldilocks GoldilocksExt3 K) (params : FriParams)
  (shape : ClaimShape) (wf : WellFormed m params shape) {friMmcs : Mmcs GoldilocksExt3 Digest}
  (friH : HonestMmcs friMmcs) (w : Committed Goldilocks K) (points values : Array GoldilocksExt3)

/-- The final polynomial of the binary prover for the schedule `sched` and the challenges
`betas`. -/
noncomputable def finalPolyOfT (sched : TensorSchedule GoldilocksExt3)
    (betas : Array GoldilocksExt3) : Array GoldilocksExt3 :=
  Array.ofFn (n := params.finalPolyLen) fun k =>
    rep m ((HonestTensor.wordT m params shape wf w points values sched betas
      (numRounds params shape)).coeff k.val)

/-- **The transcript of the binary prover** as a routine. -/
noncomputable def progT : Pw Unit :=
  friProg (values.toList.map .ext) (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
    (numRounds params shape) params.commitPowBits params.queryPowBits
    (HonestTensor.roundCommitT m params shape wf friH w points values)
    (fun sched betas => finalMessage (numRounds params shape)
      (finalPolyOfT m params shape wf w points values sched betas))

theorem runH_progT (chal : Challenger ChallengerState Goldilocks GoldilocksExt3 Digest)
    (g : ChallengerState → ℕ → Goldilocks) (s : ChallengerState) :
    (runH chal g (progT m params shape wf friH w points values) s).2.2 =
      (honestChallengesTensor m params shape wf friH chal s w points values g).powOk := by
  unfold progT friProg
  simp only [runH]
  rw [runH_sampleManyP, runH_sampleManyP]
  have h3 := (runH_roundsP chal g params
    (HonestTensor.roundCommitT m params shape wf friH w points values
      (HonestTensor.scheduleOf shape params chal s values).1)
    (fun betas => Pw.absorb (finalMessage (numRounds params shape)
      (finalPolyOfT m params shape wf w points values
        (HonestTensor.scheduleOf shape params chal s values).1 betas))
      (Pw.grind params.queryPowBits (Pw.done ())))
    (HonestTensor.scheduleOf shape params chal s values).2 (numRounds params shape) 0).2.2
  rw [Nat.zero_add] at h3
  have h3' : (true && _) = _ := h3
  rw [Bool.true_and] at h3'
  refine h3'.trans ?_
  simp only [runH, Bool.and_true]
  rfl

/-- The final polynomial under the schedule `arities`, for the schedule `sched` and the
challenges `betas`. -/
noncomputable def finalPolyOfM (arities : List ℕ) (sched : TensorSchedule GoldilocksExt3)
    (betas : Array GoldilocksExt3) : Array GoldilocksExt3 :=
  Array.ofFn (n := params.finalPolyLen) fun k =>
    rep m ((HonestTensor.wordM m params shape arities wf w points values sched betas
      arities.length).coeff k.val)

/-- **The transcript of the prover on the canonical variable-arity schedule** as a routine. -/
noncomputable def progM : Pw Unit :=
  friProg (values.toList.map .ext) (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
    (scheduleOfShape params shape).length params.commitPowBits params.queryPowBits
    (HonestTensor.roundCommitM m params shape (scheduleOfShape params shape) wf friH w points
      values)
    (fun sched betas => finalMessageMulti (scheduleOfShape params shape)
      (finalPolyOfM m params shape wf w points values (scheduleOfShape params shape) sched betas))

theorem runH_progM (chal : Challenger ChallengerState Goldilocks GoldilocksExt3 Digest)
    (g : ChallengerState → ℕ → Goldilocks) (s : ChallengerState) :
    (runH chal g (progM m params shape wf friH w points values) s).2.2 =
      (honestChallengesTensorMulti m params shape wf friH chal s w points values g).powOk := by
  unfold progM friProg
  simp only [runH]
  rw [runH_sampleManyP, runH_sampleManyP]
  have h3 := (runH_roundsP chal g params
    (HonestTensor.roundCommitM m params shape (scheduleOfShape params shape) wf friH w points
      values (HonestTensor.scheduleOf shape params chal s values).1)
    (fun betas => Pw.absorb (finalMessageMulti (scheduleOfShape params shape)
      (finalPolyOfM m params shape wf w points values (scheduleOfShape params shape)
        (HonestTensor.scheduleOf shape params chal s values).1 betas))
      (Pw.grind params.queryPowBits (Pw.done ())))
    (HonestTensor.scheduleOf shape params chal s values).2
    (scheduleOfShape params shape).length 0).2.2
  rw [Nat.zero_add] at h3
  have h3' : (true && _) = _ := h3
  rw [Bool.true_and] at h3'
  refine h3'.trans ?_
  simp only [runH, Bool.and_true]
  rfl

end Honest

/-! ## The opening prover of the pinned verifier -/

/-- **The transcript of the opening prover of the pinned verifier** (`tensorPcsProve`) on the
claims `claims`: `progM` or `progT` when the first domain exists in the field, nothing
otherwise. -/
noncomputable def pcsProg (multiArity : Bool) {friMmcs : Mmcs GoldilocksExt3 Digest}
    (friH : HonestMmcs friMmcs) (params : FriParams) (cw : Committed Goldilocks Fp3Model)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) : Pw Unit :=
  if h : logMaxHeight params.logBlowup (claimShape claims) ≤ TwoAdicOps.twoAdicity (F := Goldilocks)
  then
    if multiArity then
      progM starkModel.toFieldModel params (claimShape claims) (starkModel.wellFormed params _ h)
        friH cw (claimPoints claims) (claimValues claims)
    else
      progT starkModel.toFieldModel params (claimShape claims) (starkModel.wellFormed params _ h)
        friH cw (claimPoints claims) (claimValues claims)
  else .done ()

/-- **If the routine of the opening prover passes, its condition holds.** -/
theorem tensorPowOk_of_runH (multiArity : Bool) {friMmcs : Mmcs GoldilocksExt3 Digest}
    (friH : HonestMmcs friMmcs) (chal : Challenger ChallengerState Goldilocks GoldilocksExt3 Digest)
    (g : ChallengerState → ℕ → Goldilocks) (s : ChallengerState) (params : FriParams)
    (cw : Committed Goldilocks Fp3Model) (claims : Array (CommitmentOpening GoldilocksExt3 Digest))
    (h : (runH chal g (pcsProg multiArity friH params cw claims) s).2.2 = true) :
    tensorPowOk starkModel multiArity friH chal g s params cw claims := by
  intro hlog
  simp only [pcsProg, hlog, ↓reduceDIte] at h
  cases multiArity
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rwa [runH_progT] at h
  · simp only [↓reduceIte] at h ⊢
    rwa [runH_progM] at h

/-! ## Cost and queries -/

/-- The cost of a search with `W` candidates at difficulty `b`: none at zero. -/
noncomputable def powFail (W b : ℕ) : ℝ := if b = 0 then 0 else powRate W b

theorem powFail_nonneg (W b : ℕ) : 0 ≤ powFail W b := by
  unfold powFail
  split
  · exact le_rfl
  · exact powRate_nonneg W b

/-- The number of folding rounds of the opening prover on claims of shape `shape`. -/
def friRounds (multiArity : Bool) (params : FriParams) (shape : ClaimShape) : ℕ :=
  if multiArity then (scheduleOfShape params shape).length else numRounds params shape

/-- The number of extension samples of the opening prover up to its last search. -/
def friSamples (multiArity : Bool) (params : FriParams) (shape : ClaimShape) : ℕ :=
  tensorNumChallenges (maxWidth shape) +
    tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) +
    friRounds multiArity params shape

/-- **The cost of the opening prover's transcript**, with `W` candidates per search: each sample
exhausts its fuel with probability at most `3 · rejectProb 256`, each search of a folding round
fails with probability at most `powFail W commitPowBits`, the last search with probability at most
`powFail W queryPowBits`. -/
noncomputable def friCost (W : ℕ) (multiArity : Bool) (params : FriParams) (shape : ClaimShape) :
    ℝ :=
  friSamples multiArity params shape * (3 * rejE) +
    friRounds multiArity params shape * powFail W params.commitPowBits +
    powFail W params.queryPowBits

theorem friCost_nonneg (W : ℕ) (multiArity : Bool) (params : FriParams) (shape : ClaimShape) :
    0 ≤ friCost W multiArity params shape := by
  unfold friCost
  have := rejE_nonneg
  have := powFail_nonneg W params.commitPowBits
  have := powFail_nonneg W params.queryPowBits
  positivity

/-- The number of transcript queries of the opening prover's transcript, with `W` candidates per
search. -/
def friQueries (W : ℕ) (multiArity : Bool) (params : FriParams) (shape : ClaimShape) : ℕ :=
  (tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) * extQueries +
    (friRounds multiArity params shape * (W + extQueries) + W)

section Cost

variable (W : ℕ)

local notation "φ" => powRate W

theorem eW_rd_sampleManyP {c : ℝ} (hc : 0 ≤ c) :
    ∀ (n : ℕ) (k : List GoldilocksExt3 → Pw α), (∀ cs, eW id (rd φ (k cs)) ≤ c) →
      eW id (rd φ (sampleManyP n k)) ≤ c + n * (3 * rejE)
  | 0, k, h => by rw [Nat.cast_zero, zero_mul, add_zero]; exact h []
  | n + 1, k, h => by
    have hr := rejE_nonneg
    refine (eW_rd_sample_le (powRate_nonneg W) (c0 := c + n * (3 * rejE))
      (add_nonneg hc (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
      fun r => eW_rd_sampleManyP hc n _ fun rs => h (r :: rs)).trans (le_of_eq ?_)
    push_cast
    ring

theorem eW_rd_roundsP (cb : ℕ) (commitOf : Array GoldilocksExt3 → ℕ → Digest)
    (fin : Array GoldilocksExt3 → Pw α) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ betas, eW id (rd φ (fin betas)) ≤ c) :
    ∀ (m i : ℕ) (betas : Array GoldilocksExt3),
      eW id (rd φ (roundsP cb commitOf fin m i betas)) ≤ c + m * (3 * rejE + powFail W cb)
  | 0, _, betas => by rw [Nat.cast_zero, zero_mul, add_zero]; exact h betas
  | m + 1, i, betas => by
    have hr := rejE_nonneg
    have hp := powFail_nonneg W cb
    show eW id (rd φ (Pw.grind cb (Pw.sample fun b => roundsP cb commitOf fin m (i + 1)
      (betas.push b)))) ≤ _
    rw [eW_rd_grind]
    have hs := eW_rd_sample_le (powRate_nonneg W) (c0 := c + m * (3 * rejE + powFail W cb))
      (add_nonneg hc (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
      fun b => eW_rd_roundsP cb commitOf fin hc h m (i + 1) (betas.push b)
    have he : (if cb = 0 then (0 : ℝ) else φ cb) = powFail W cb := rfl
    rw [he]
    have e : ((m + 1 : ℕ) : ℝ) * (3 * rejE + powFail W cb) =
        (m : ℝ) * (3 * rejE + powFail W cb) + (3 * rejE + powFail W cb) := by push_cast; ring
    rw [e]
    linarith

theorem eW_rd_friProg (vals : List Obs) (maxW maxO n cb qb : ℕ)
    (commitOf : TensorSchedule GoldilocksExt3 → Array GoldilocksExt3 → ℕ → Digest)
    (finMsg : TensorSchedule GoldilocksExt3 → Array GoldilocksExt3 → List Obs) :
    eW id (rd φ (friProg vals maxW maxO n cb qb commitOf finMsg)) ≤
      ((tensorNumChallenges maxW + tensorNumChallenges maxO + n : ℕ) : ℝ) * (3 * rejE) +
        n * powFail W cb + powFail W qb := by
  have hr := rejE_nonneg
  have hq := powFail_nonneg W qb
  have hfin : ∀ (sched : TensorSchedule GoldilocksExt3) (betas : Array GoldilocksExt3),
      eW id (rd φ (Pw.absorb (finMsg sched betas) (Pw.grind qb (Pw.done ())) : Pw Unit)) ≤
        powFail W qb := fun sched betas => by
    show eW id (rd φ (Pw.grind qb (Pw.done ()) : Pw Unit)) ≤ _
    rw [eW_rd_grind]
    show (0 : ℝ) + _ ≤ _
    rw [zero_add]
    exact le_of_eq rfl
  show eW id (rd φ (sampleManyP (tensorNumChallenges maxW) _)) ≤ _
  refine (eW_rd_sampleManyP W (c := tensorNumChallenges maxO * (3 * rejE) +
      (powFail W qb + n * (3 * rejE + powFail W cb)))
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (add_nonneg hq (mul_nonneg (Nat.cast_nonneg _) (by linarith [powFail_nonneg W cb]))))
      _ _ fun cs => ?_).trans
    (le_of_eq (by push_cast; ring))
  refine (eW_rd_sampleManyP W (c := powFail W qb + n * (3 * rejE + powFail W cb))
      (add_nonneg hq (mul_nonneg (Nat.cast_nonneg _) (by linarith [powFail_nonneg W cb])))
      _ _ fun os => ?_).trans (le_of_eq (by ring))
  exact eW_rd_roundsP W cb _ _ hq (hfin _) n 0 #[]

theorem qb_sampleManyP {N : ℕ} :
    ∀ (n : ℕ) (k : List GoldilocksExt3 → Pw α), (∀ cs, QB W (k cs) N) →
      QB W (sampleManyP n k) (n * extQueries + N)
  | 0, k, h => by rw [Nat.zero_mul, Nat.zero_add]; exact h []
  | n + 1, k, h => by
    have e : (n + 1) * extQueries + N = extQueries + (n * extQueries + N) := by ring
    rw [e]
    refine And.intro (Nat.le_add_right _ _) (fun r => ?_)
    rw [Nat.add_sub_cancel_left]
    exact qb_sampleManyP n _ fun rs => h (r :: rs)

theorem qb_roundsP (cb : ℕ) (commitOf : Array GoldilocksExt3 → ℕ → Digest)
    (fin : Array GoldilocksExt3 → Pw α) {N : ℕ} (h : ∀ betas, QB W (fin betas) N) :
    ∀ (m i : ℕ) (betas : Array GoldilocksExt3),
      QB W (roundsP cb commitOf fin m i betas) (m * (W + extQueries) + N)
  | 0, _, betas => by rw [Nat.zero_mul, Nat.zero_add]; exact h betas
  | m + 1, i, betas => by
    have e : (m + 1) * (W + extQueries) + N = W + (extQueries + (m * (W + extQueries) + N)) := by
      ring
    rw [e]
    refine And.intro (Nat.le_add_right _ _) ?_
    rw [Nat.add_sub_cancel_left]
    refine And.intro (Nat.le_add_right _ _) (fun b => ?_)
    rw [Nat.add_sub_cancel_left]
    exact qb_roundsP cb commitOf fin h m (i + 1) (betas.push b)

theorem qb_friProg (vals : List Obs) (maxW maxO n cb qb : ℕ)
    (commitOf : TensorSchedule GoldilocksExt3 → Array GoldilocksExt3 → ℕ → Digest)
    (finMsg : TensorSchedule GoldilocksExt3 → Array GoldilocksExt3 → List Obs) :
    QB W (friProg vals maxW maxO n cb qb commitOf finMsg)
      ((tensorNumChallenges maxW + tensorNumChallenges maxO) * extQueries +
        (n * (W + extQueries) + W)) := by
  show QB W (sampleManyP (tensorNumChallenges maxW) _) _
  have e : (tensorNumChallenges maxW + tensorNumChallenges maxO) * extQueries +
      (n * (W + extQueries) + W) = tensorNumChallenges maxW * extQueries +
        (tensorNumChallenges maxO * extQueries + (n * (W + extQueries) + W)) := by ring
  rw [e]
  refine qb_sampleManyP W _ _ fun cs => qb_sampleManyP W _ _ fun os => ?_
  exact qb_roundsP W cb _
    (fun betas => Pw.absorb (finMsg (schedOf maxW maxO cs os) betas) (Pw.grind qb (Pw.done ())))
    (fun betas => And.intro le_rfl trivial) n 0 #[]

end Cost

theorem eW_rd_pcsProg_le (W : ℕ) (multiArity : Bool) {friMmcs : Mmcs GoldilocksExt3 Digest}
    (friH : HonestMmcs friMmcs) (params : FriParams) (cw : Committed Goldilocks Fp3Model)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    eW id (rd (powRate W) (pcsProg multiArity friH params cw claims)) ≤
      friCost W multiArity params (claimShape claims) := by
  unfold pcsProg
  split
  · cases multiArity
    · simp only [Bool.false_eq_true, ↓reduceIte, friCost, friSamples, friRounds]
      exact eW_rd_friProg W _ _ _ _ _ _ _ _
    · simp only [↓reduceIte, friCost, friSamples, friRounds]
      exact eW_rd_friProg W _ _ _ _ _ _ _ _
  · exact friCost_nonneg W multiArity params _

theorem qb_pcsProg (W : ℕ) (multiArity : Bool) {friMmcs : Mmcs GoldilocksExt3 Digest}
    (friH : HonestMmcs friMmcs) (params : FriParams) (cw : Committed Goldilocks Fp3Model)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    QB W (pcsProg multiArity friH params cw claims)
      (friQueries W multiArity params (claimShape claims)) := by
  unfold pcsProg
  split
  · cases multiArity
    · simp only [Bool.false_eq_true, ↓reduceIte, friQueries, friRounds]
      exact qb_friProg W _ _ _ _ _ _ _ _
    · simp only [↓reduceIte, friQueries, friRounds]
      exact qb_friProg W _ _ _ _ _ _ _ _
  · exact True.intro

end Cryptix.CertiFRI.P3.PowProgram
