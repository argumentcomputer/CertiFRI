import CryptixProofs.CertiFRI.P3.ByteZkStreamCompose
import CryptixProofs.CertiFRI.P3.ByteZkStreamPhases

/-!
# The law of the challenge prefix, assembled from the laws of its phases

`PrefixAlgLaw` (`P3/ByteZkStreamCompose.lean`) at `algSampleRC`: the challenges `ζ`, `r₀`, `r₁`,
the opening challenges and `β₀` that the lazily sampled challenge prefix draws have, read in
`Fp3Model`, the uniform law up to an explicit error. The prefix is cut into the phases that draw
them:

* `preZO`: the STARK part up to the state `zStart x` from which `ζ` is drawn (`starkRunO_eq`);
* the `ζ` draw, `sampleExt3O` from `zStart x`;
* the batching schedule, `scheduleO` from `sStart x z` (the state after the claimed values);
* `friRestO`: the folding rounds (round `0` draws `β₀` after its proof-of-work check), the final
  proof of work and the query indices.

`chalPrefixO_eq` restates `chalPrefixO` in this shape. Each phase has a law (`LawZ`, `LawS`,
`LawP`): from a good start, the challenges it draws have the uniform law up to its error. The
start of each phase is good except with a small probability (`FreshZ`, `FreshS`, `FreshP`).
`prefixAlgLaw_of_phases` composes them (`expect_le_of_good`).

## The laws of the phases (proved)

* `lawZ`: from `goodZ M` (not exhausted, fresh transcript query, log of at most `M` entries) the
  `ζ` draw is uniform up to `deltaZ M = 3 · rejectProb 256 + N₃ (M + N₃) / 2^256`
  (`ext3DrawClose`, `expect_ext3M_le`).
* `lawS`: the schedule is one word program (`schedW`, `expect_scheduleO_test`); from `goodS`
  (hash-next fresh start, at least two and at most `C1` column draws, `kOpen` opening draws) its
  first two column challenges and its opening challenges are uniform up to `deltaS`
  (`run_close`, `ideal_schedW_le`).
* `lawP`: the folding phase is round `0` then the later rounds (`friRunO_succ`), which keep `β₀`
  (`friRunFrom_betas`); from `goodP` (the check's queries fresh after round `0`'s commitment) `β₀`
  is uniform up to `deltaP` (`powExt3Close` with `pow_hdist`: the candidate witnesses below `p`
  have distinct bytes).

## Results

* `prefixAlgLaw_shipped`: `PrefixAlgLaw` at `algSampleRC` with
  `δ = deltaZ M + (deltaS kOpen M C1 + deltaP fuel M + εP) + εS + εZ`, from `FreshZ`, `FreshS`,
  `FreshP` at `goodZ`, `goodS`, `goodP`.
* `streamAlgLaw_shipped`: `StreamAlgLaw` with the same `δ` (`streamAlgLaw_of_prefixLaw`).
* `streamAlgLaw_of_eq`: the same bound for any reading of the challenges equal to `streamChal`,
  such as that of the memoized prover.

## Not covered

`FreshZ`, `FreshS`, `FreshP`: that the transcript query starting each phase is fresh and the
state not exhausted, except with the stated probability. Each start's input begins with the last
digest of the previous draw, a fresh uniform digest, so its query is a key of the log with
probability about `(m + 1) / 2^256`; the commitments between draws only add Merkle queries,
whose keys differ from transcript keys (`DomainSep.leafInput_ne_transcriptInput`,
`nodeInput_ne_transcriptInput`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.Zk.HidingProver

/-! ## The phases of the prefix -/

section Phases

/-- What the STARK part has drawn before `ζ`: the stage-1 commitment, the lookup challenges with
the state after them, the stage-2 commitment, `α` with the state after it, and the quotient
commitment. -/
abbrev PreZ : Type :=
  Digest × (Ext × Ext × ChallengerState) × Digest × (Ext × ChallengerState) × Digest

/-- The STARK part up to the `ζ` draw. -/
def preZO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts) (cl : ByteZk.Claims) :
    OracleComp ByteAns PreZ :=
  (saltedCommitO .v6ZkSingle saltedEntriesBytes alg.stage1 salts.stage1).bind fun c1 =>
  (lookupChallengesO .v6ZkSingle
    (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub c1 cl))).bind fun lc =>
  (saltedCommitO .v6ZkSingle saltedEntriesBytes (alg.stage2 lc.1 lc.2.1) salts.stage2).bind
    fun c2 =>
  (ByteZk.sampleExt3O .v6ZkSingle
    (obs3 lc.2.2 (.digest c2 :: (alg.accs lc.1 lc.2.1).toList.map .ext))).bind fun alpha =>
  (saltedCommitO .v6ZkSingle saltedEntriesBytes (alg.quotient lc.1 lc.2.1 alpha.1)
    salts.quotient).bind fun c3 =>
  .pure (c1, lc, c2, alpha, c3)

/-- The state from which `ζ` is drawn: after `α` and the quotient commitment. -/
def zStart (x : PreZ) : ChallengerState := x.2.2.2.1.2.observe3 (.digest x.2.2.2.2)

/-- The STARK run of the drawn values. -/
def mkSR (alg : HidingAlg) (x : PreZ) (z : Ext × ChallengerState) : StarkRun :=
  { stage1Commit := x.1, stage2Commit := x.2.2.1, quotientCommit := x.2.2.2.2,
    accs := alg.accs x.2.1.1 x.2.1.2.1, ch := ⟨x.2.1.1, x.2.1.2.1, x.2.2.2.1.1, z.1⟩,
    lookupState := x.2.1.2.2, state := z.2 }

theorem starkRunO_eq (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (cl : ByteZk.Claims) :
    starkRunO pk alg salts cl = (preZO pk alg salts cl).bind fun x =>
      (ByteZk.sampleExt3O .v6ZkSingle (zStart x)).bind fun z => .pure (mkSR alg x z) := by
  simp only [starkRunO, preZO, OracleComp.bind_assoc, OracleComp.pure_bind]
  rfl

/-- The opening claims of the drawn values. -/
def clOf (pk : ProvingKey) (alg : HidingAlg) (x : PreZ) (z : Ext × ChallengerState) :
    Array (CommitmentOpening Ext Digest) :=
  claimsOfRun pk.pub (mkSR alg x z) (alg.opened (mkSR alg x z).ch)

/-- The state from which the batching schedule is drawn: after the claimed values. -/
def sStart (pk : ProvingKey) (alg : HidingAlg) (x : PreZ) (z : Ext × ChallengerState) :
    ChallengerState :=
  obs3 z.2 ((Fri.claimValues (clOf pk alg x z)).toList.map .ext)

/-- The widest matrix of the claims. -/
def mwOf (pk : ProvingKey) (alg : HidingAlg) (x : PreZ) (z : Ext × ChallengerState) : ℕ :=
  Fri.maxWidth (Fri.claimShape (clOf pk alg x z))

/-- The most opening groups of one height of the claims. -/
def moOf (pk : ProvingKey) (alg : HidingAlg) (x : PreZ) (z : Ext × ChallengerState) : ℕ :=
  Fri.maxOpeningsPerHeight pk.pub.sys.fri.logBlowup (Fri.claimShape (clOf pk alg x z))

/-- The FRI part after the batching schedule: the folding rounds, the final proof of work and
the query indices. -/
def friRestO (params : FriParams) (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (fuel : ℕ) (claims : Array (CommitmentOpening Ext Digest))
    (sched : Fri.TensorSchedule Ext × ChallengerState) : OracleComp ByteAns FriRun :=
  (friRunO alg salts ch sched.1 params.commitPowBits fuel sched.2
    (Fri.scheduleOfShape params (Fri.claimShape claims)).length).bind fun rr =>
  (powCheckO .v6ZkSingle params.queryPowBits fuel
    (obs3 rr.state (Fri.finalMessageMulti (Fri.scheduleOfShape params (Fri.claimShape claims))
      (alg.finalPoly ch sched.1 rr.betas)))).bind fun pq =>
  (sampleIndicesO .v6ZkSingle (Fri.logMaxHeight params.logBlowup (Fri.claimShape claims))
    params.numQueries pq.2.2).bind fun idx =>
  .pure
    { sched := sched.1, rounds := rr, finalPoly := alg.finalPoly ch sched.1 rr.betas,
      queryWitness := pq.1, queryPowOk := pq.2.1, indices := idx.toArray }

theorem friOutO_eq (params : FriParams) (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (fuel : ℕ) (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) :
    friOutO params alg salts ch fuel claims s =
      (scheduleO .v6ZkSingle (obs3 s ((Fri.claimValues claims).toList.map .ext))
        (Fri.maxWidth (Fri.claimShape claims))
        (Fri.maxOpeningsPerHeight params.logBlowup (Fri.claimShape claims))).bind
        (friRestO params alg salts ch fuel claims) := rfl

/-- **The challenge prefix in phases.** -/
theorem chalPrefixO_eq (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (cl : ByteZk.Claims) (fuel : ℕ) :
    chalPrefixO pk alg salts cl fuel = (preZO pk alg salts cl).bind fun x =>
      (ByteZk.sampleExt3O .v6ZkSingle (zStart x)).bind fun z =>
        (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)).bind
          fun sched => (friRestO pk.pub.sys.fri alg salts (mkSR alg x z).ch fuel
            (clOf pk alg x z) sched).bind fun fr => .pure (mkSR alg x z, fr) := by
  unfold chalPrefixO
  rw [starkRunO_eq]
  simp only [OracleComp.bind_assoc, OracleComp.pure_bind, friOutO_eq]
  rfl

theorem friRestO_sched (params : FriParams) (alg : HidingAlg) (salts : HidingSalts)
    (ch : StarkChal) (fuel : ℕ) (claims : Array (CommitmentOpening Ext Digest))
    (sched : Fri.TensorSchedule Ext × ChallengerState) (l l' : Log ByteAns) (fr : FriRun)
    (h : Outcome (friRestO params alg salts ch fuel claims sched) l fr l') :
    fr.sched = sched.1 := by
  obtain ⟨rr, l₁, -, h₁⟩ := outcome_bind.mp h
  obtain ⟨pq, l₂, -, h₂⟩ := outcome_bind.mp h₁
  obtain ⟨idx, l₃, -, h₃⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, -⟩ := h₃
  rfl

end Phases

/-! ## The samples of the phases -/

/-- The column and opening challenges of a schedule, read in `Fp3Model`. -/
noncomputable def schedSample (kOpen : ℕ) (t : Fri.TensorSchedule Ext) :
    (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model) :=
  ((GoldilocksExt3.toModel (t.colChallenges.getD 0 0),
      GoldilocksExt3.toModel (t.colChallenges.getD 1 0)),
    fun b => GoldilocksExt3.toModel (t.openChallenges.getD b 0))

theorem algSampleRC_pair (kOpen : ℕ) (alg : HidingAlg) (x : PreZ) (z : Ext × ChallengerState)
    (fr : FriRun) :
    algSampleRC kOpen (chalOfPair (mkSR alg x z, fr)) =
      (GoldilocksExt3.toModel z.1, ((schedSample kOpen fr.sched).1,
        ((schedSample kOpen fr.sched).2,
          GoldilocksExt3.toModel (fr.rounds.betas.getD 0 0)))) := rfl

/-! ## The laws of the phases and the composition -/

section Compose

variable (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg) (kOpen : ℕ)

/-- **The law of the `ζ` draw** from a good start: the drawn value, read in `Fp3Model`, is
uniform up to `δ`. -/
def LawZ (GoodZ : HidingSalts → ByteZk.Claims → PreZ → Log ByteAns → Prop) (δ : ℝ) : Prop :=
  ∀ salts cl x l, GoodZ salts cl x l → ∀ φ : Fp3Model → ℝ, (∀ a, 0 ≤ φ a) → (∀ a, φ a ≤ 1) →
    expect (fun z _ => φ (GoldilocksExt3.toModel z.1)) (ByteZk.sampleExt3O .v6ZkSingle (zStart x))
      l ≤ avg φ + δ

/-- **The law of the batching schedule** from a good start: the first two column challenges and
the first `kOpen` opening challenges, read in `Fp3Model`, are uniform up to `δ`. -/
def LawS (GoodS : HidingSalts → ByteZk.Claims → PreZ → Ext × ChallengerState → Log ByteAns → Prop)
    (δ : ℝ) : Prop :=
  ∀ salts cl x z l, GoodS salts cl x z l →
    ∀ ψ : (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model) → ℝ, (∀ a, 0 ≤ ψ a) → (∀ a, ψ a ≤ 1) →
      expect (fun sched _ => ψ (schedSample kOpen sched.1))
        (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l ≤
        avg ψ + δ

/-- **The law of the first folding challenge** from a good start of the folding phase: `β₀`,
read in `Fp3Model`, is uniform up to `δ`. -/
def LawP (GoodP : HidingSalts → ByteZk.Claims → PreZ → Ext × ChallengerState →
      Fri.TensorSchedule Ext × ChallengerState → Log ByteAns → Prop) (δ : ℝ) : Prop :=
  ∀ salts cl x z sched l, GoodP salts cl x z sched l →
    ∀ φ : Fp3Model → ℝ, (∀ a, 0 ≤ φ a) → (∀ a, φ a ≤ 1) →
      expect (fun fr _ => φ (GoldilocksExt3.toModel (fr.rounds.betas.getD 0 0)))
        (friRestO pk.pub.sys.fri alg salts (mkSR alg x z).ch fuel (clOf pk alg x z) sched) l ≤
        avg φ + δ

/-- The `ζ` draw starts well, except with probability `ε`. -/
def FreshZ (GoodZ : HidingSalts → ByteZk.Claims → PreZ → Log ByteAns → Prop) (ε : ℝ) : Prop :=
  ∀ salts cl, prob (fun x l => ¬ GoodZ salts cl x l) (preZO pk alg salts cl) [] ≤ ε

/-- After a good start of the `ζ` draw, the schedule starts well, except with probability `ε`. -/
def FreshS (GoodZ : HidingSalts → ByteZk.Claims → PreZ → Log ByteAns → Prop)
    (GoodS : HidingSalts → ByteZk.Claims → PreZ → Ext × ChallengerState → Log ByteAns → Prop)
    (ε : ℝ) : Prop :=
  ∀ salts cl x l, Outcome (preZO pk alg salts cl) [] x l → GoodZ salts cl x l →
    prob (fun z l' => ¬ GoodS salts cl x z l') (ByteZk.sampleExt3O .v6ZkSingle (zStart x)) l ≤ ε

/-- After a good start of the schedule, the folding phase starts well, except with
probability `ε`. -/
def FreshP (GoodS : HidingSalts → ByteZk.Claims → PreZ → Ext × ChallengerState → Log ByteAns → Prop)
    (GoodP : HidingSalts → ByteZk.Claims → PreZ → Ext × ChallengerState →
      Fri.TensorSchedule Ext × ChallengerState → Log ByteAns → Prop) (ε : ℝ) : Prop :=
  ∀ salts cl x z l, GoodS salts cl x z l →
    prob (fun sched l' => ¬ GoodP salts cl x z sched l')
      (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l ≤ ε

theorem ind_eq_one' {p : Prop} (h : p) : DecodeZk.ind p = 1 := by
  unfold DecodeZk.ind
  simp [h]

/-- **One step of the composition**: a function `V` (at most `1`) of the outcomes of `c` that is
at most `h + e` on the good outcomes, with `h` averaging to at most `I` and the bad outcomes of
probability at most `ε`, averages to at most `I + e + ε`. -/
theorem expect_le_of_good {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns)
    (V : α → Log ByteAns → ℝ) (hV1 : ∀ a l', V a l' ≤ 1) (h : α → ℝ) (hh0 : ∀ a, 0 ≤ h a)
    (Good : α → Log ByteAns → Prop) {I e ε : ℝ} (he : 0 ≤ e)
    (hk : ∀ a l', Outcome c l a l' → Good a l' → V a l' ≤ h a + e)
    (hc : expect (fun a _ => h a) c l ≤ I) (hbad : prob (fun a l' => ¬ Good a l') c l ≤ ε) :
    expect V c l ≤ I + e + ε := by
  have hpt : ∀ a l', Outcome c l a l' → V a l' ≤ h a + e + DecodeZk.ind (¬ Good a l') := by
    intro a l' hout
    by_cases hg : Good a l'
    · rw [DecodeZk.ind_of_not (not_not_intro hg), add_zero]
      exact hk a l' hout hg
    · rw [ind_eq_one' hg]
      linarith [hV1 a l', hh0 a]
  refine (expect_mono_of_outcome hpt).trans ?_
  rw [expect_add, expect_add, expect_const]
  have hind : expect (fun a l' => DecodeZk.ind (¬ Good a l')) c l =
      prob (fun a l' => ¬ Good a l') c l := rfl
  rw [hind]
  linarith

variable (salts : HidingSalts) (cl : ByteZk.Claims) (f : DecodeZk.AlgSample kOpen → ℝ)

/-- The folding phase's expectation of the test. -/
noncomputable def V4 (x : PreZ) (z : Ext × ChallengerState)
    (sched : Fri.TensorSchedule Ext × ChallengerState) (l : Log ByteAns) : ℝ :=
  expect (fun fr _ => f (algSampleRC kOpen (chalOfPair (mkSR alg x z, fr))))
    (friRestO pk.pub.sys.fri alg salts (mkSR alg x z).ch fuel (clOf pk alg x z) sched) l

/-- The schedule's expectation of the test. -/
noncomputable def V3 (x : PreZ) (z : Ext × ChallengerState) (l : Log ByteAns) : ℝ :=
  expect (fun sched l' => V4 pk fuel alg kOpen salts f x z sched l')
    (scheduleO .v6ZkSingle (sStart pk alg x z) (mwOf pk alg x z) (moOf pk alg x z)) l

/-- The `ζ` draw's expectation of the test. -/
noncomputable def V2 (x : PreZ) (l : Log ByteAns) : ℝ :=
  expect (fun z l' => V3 pk fuel alg kOpen salts f x z l')
    (ByteZk.sampleExt3O .v6ZkSingle (zStart x)) l

theorem expect_chalPrefixO_eq :
    expect (fun p _ => f (algSampleRC kOpen (chalOfPair p))) (chalPrefixO pk alg salts cl fuel)
      [] = expect (fun x l => V2 pk fuel alg kOpen salts f x l) (preZO pk alg salts cl) [] := by
  rw [chalPrefixO_eq]
  simp only [expect_bind, expect_pure]
  rfl

theorem V4_le_one (hf1 : ∀ a, f a ≤ 1) (x z sched l) :
    V4 pk fuel alg kOpen salts f x z sched l ≤ 1 :=
  expect_le_one_of (fun _ _ => hf1 _) _ _

theorem V3_le_one (hf1 : ∀ a, f a ≤ 1) (x z l) : V3 pk fuel alg kOpen salts f x z l ≤ 1 :=
  expect_le_one_of (fun _ _ => V4_le_one pk fuel alg kOpen salts f hf1 _ _ _ _) _ _

theorem V2_le_one (hf1 : ∀ a, f a ≤ 1) (x l) : V2 pk fuel alg kOpen salts f x l ≤ 1 :=
  expect_le_one_of (fun _ _ => V3_le_one pk fuel alg kOpen salts f hf1 _ _ _) _ _

/-- The average of `f` over the samples after `ζ`. -/
noncomputable def avgAfterZ (ζ : Fp3Model) : ℝ := avg fun r => f (ζ, r)

/-- The average of `f` over `β₀`. -/
noncomputable def avgAfterS (ζ : Fp3Model) (q : (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model)) :
    ℝ := avg fun β => f (ζ, (q.1, (q.2, β)))

theorem avg_avgAfterS (ζ : Fp3Model) :
    avg (avgAfterS kOpen f ζ) = avgAfterZ kOpen f ζ := by
  show avg (fun q : (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model) =>
    avg fun β => f (ζ, (q.1, (q.2, β)))) = avg fun r => f (ζ, r)
  rw [avg_prod, avg_prod (fun r : (Fp3Model × Fp3Model) × ((Fin kOpen → Fp3Model) × Fp3Model) =>
    f (ζ, r))]
  refine congrArg avg (funext fun rc => ?_)
  rw [avg_prod (fun r : (Fin kOpen → Fp3Model) × Fp3Model => f (ζ, (rc, r)))]

/-- **The composition of the phases.** -/
theorem prefixAlgLaw_of_phases {nF H L : ℕ} {Cf : Type} (toC : RunChal → Cf)
    (toAlg : Cf → DecodeZk.AlgSample kOpen) (htoAlg : ∀ c, toAlg (toC c) = algSampleRC kOpen c)
    (GoodZ : HidingSalts → ByteZk.Claims → PreZ → Log ByteAns → Prop)
    (GoodS : HidingSalts → ByteZk.Claims → PreZ → Ext × ChallengerState → Log ByteAns → Prop)
    (GoodP : HidingSalts → ByteZk.Claims → PreZ → Ext × ChallengerState →
      Fri.TensorSchedule Ext × ChallengerState → Log ByteAns → Prop)
    {δZ δS δP εZ εS εP : ℝ} (hδZ : 0 ≤ δZ) (hδS : 0 ≤ δS) (hδP : 0 ≤ δP) (hεS : 0 ≤ εS)
    (hεP : 0 ≤ εP)
    (hZ : LawZ GoodZ δZ) (hS : LawS pk alg kOpen GoodS δS) (hP : LawP pk fuel alg GoodP δP)
    (hfZ : FreshZ pk alg GoodZ εZ) (hfS : FreshS pk alg GoodZ GoodS εS)
    (hfP : FreshP pk alg GoodS GoodP εP) :
    PrefixAlgLaw pk fuel alg toC toAlg nF H L (δZ + (δS + δP + εP) + εS + εZ) := by
  intro cl f hf0 hf1
  refine avg_le_of_le fun σ => ?_
  rw [show (fun (p : StarkRun × FriRun) (_ : Log ByteAns) => f (toAlg (toC (chalOfPair p)))) =
    fun p _ => f (algSampleRC kOpen (chalOfPair p)) from funext fun p => funext fun _ => by
      rw [htoAlg], expect_chalPrefixO_eq]
  have hA0 : ∀ ζ, 0 ≤ avgAfterZ kOpen f ζ := fun ζ => le_avg_of_le fun _ => hf0 _
  have hA1 : ∀ ζ, avgAfterZ kOpen f ζ ≤ 1 := fun ζ => avg_le_of_le fun _ => hf1 _
  have hB0 : ∀ ζ q, 0 ≤ avgAfterS kOpen f ζ q := fun ζ q => le_avg_of_le fun _ => hf0 _
  have hB1 : ∀ ζ q, avgAfterS kOpen f ζ q ≤ 1 := fun ζ q => avg_le_of_le fun _ => hf1 _
  -- the folding phase
  have h4 : ∀ x z sched l, GoodP (saltsOf σ) cl x z sched l →
      V4 pk fuel alg kOpen (saltsOf σ) f x z sched l ≤
        avgAfterS kOpen f (GoldilocksExt3.toModel z.1) (schedSample kOpen sched.1) + δP := by
    intro x z sched l hg
    have hcongr : V4 pk fuel alg kOpen (saltsOf σ) f x z sched l =
        expect (fun fr _ => (fun β => f (GoldilocksExt3.toModel z.1,
          ((schedSample kOpen sched.1).1, ((schedSample kOpen sched.1).2, β))))
            (GoldilocksExt3.toModel (fr.rounds.betas.getD 0 0)))
          (friRestO pk.pub.sys.fri alg (saltsOf σ) (mkSR alg x z).ch fuel (clOf pk alg x z)
            sched) l :=
      expect_congr_of_outcome fun fr l' hfr => by
        show f (algSampleRC kOpen (chalOfPair (mkSR alg x z, fr))) = _
        rw [algSampleRC_pair, friRestO_sched _ _ _ _ _ _ _ _ _ _ hfr]
    rw [hcongr]
    exact hP (saltsOf σ) cl x z sched l hg (fun β => f (GoldilocksExt3.toModel z.1,
      ((schedSample kOpen sched.1).1, ((schedSample kOpen sched.1).2, β))))
      (fun _ => hf0 _) (fun _ => hf1 _)
  -- the schedule
  have h3 : ∀ x z l, GoodS (saltsOf σ) cl x z l →
      V3 pk fuel alg kOpen (saltsOf σ) f x z l ≤
        avgAfterZ kOpen f (GoldilocksExt3.toModel z.1) + δP + εP + δS := by
    intro x z l hg
    have hS' := hS (saltsOf σ) cl x z l hg (avgAfterS kOpen f (GoldilocksExt3.toModel z.1))
      (hB0 _) (hB1 _)
    rw [avg_avgAfterS] at hS'
    have := expect_le_of_good _ l (V4 pk fuel alg kOpen (saltsOf σ) f x z)
      (fun _ _ => V4_le_one pk fuel alg kOpen (saltsOf σ) f hf1 _ _ _ _)
      (fun sched => avgAfterS kOpen f (GoldilocksExt3.toModel z.1) (schedSample kOpen sched.1))
      (fun _ => hB0 _ _) (GoodP (saltsOf σ) cl x z) hδP
      (fun sched l' _ hg' => h4 x z sched l' hg') hS' (hfP (saltsOf σ) cl x z l hg)
    exact le_trans this (le_of_eq (by ring))
  -- the `ζ` draw
  have h2 : ∀ x l, Outcome (preZO pk alg (saltsOf σ) cl) [] x l → GoodZ (saltsOf σ) cl x l →
      V2 pk fuel alg kOpen (saltsOf σ) f x l ≤ avg f + δZ + (δS + δP + εP) + εS := by
    intro x l hx hg
    have hZ' := hZ (saltsOf σ) cl x l hg (avgAfterZ kOpen f) hA0 hA1
    have havg : avg (avgAfterZ kOpen f) = avg f := (avg_prod f).symm
    rw [havg] at hZ'
    have := expect_le_of_good _ l (V3 pk fuel alg kOpen (saltsOf σ) f x)
      (fun _ _ => V3_le_one pk fuel alg kOpen (saltsOf σ) f hf1 _ _ _)
      (fun z => avgAfterZ kOpen f (GoldilocksExt3.toModel z.1)) (fun _ => hA0 _)
      (GoodS (saltsOf σ) cl x) (e := δS + δP + εP) (by linarith)
      (fun z l' _ hg' => by have := h3 x z l' hg'; linarith) hZ'
      (hfS (saltsOf σ) cl x l hx hg)
    exact le_trans this (le_of_eq (by ring))
  -- up to the `ζ` draw
  have hconst : 0 ≤ avg f + δZ + (δS + δP + εP) + εS := by
    have := le_avg_of_le (f := f) hf0
    linarith
  have := expect_le_of_good _ [] (V2 pk fuel alg kOpen (saltsOf σ) f)
    (fun _ _ => V2_le_one pk fuel alg kOpen (saltsOf σ) f hf1 _ _)
    (fun _ => avg f + δZ + (δS + δP + εP) + εS) (fun _ => hconst) (GoodZ (saltsOf σ) cl)
    (e := 0) le_rfl (fun x l hx hg => by have := h2 x l hx hg; linarith)
    (le_of_eq (expect_const _ _ _)) (hfZ (saltsOf σ) cl)
  exact le_trans this (le_of_eq (by ring))

end Compose

/-! ## Distinct candidate witnesses -/

section Witness

theorem goldilocks_ofNat_val {v : ℕ} (hv : v < Goldilocks.order) :
    (Goldilocks.ofNat v).val.toNat = v := by
  have hv64 : v < UInt64.size := lt_trans hv (by decide)
  have hlt : v.toUInt64 < (0xFFFFFFFF00000001 : UInt64) := by
    rw [UInt64.lt_iff_toNat_lt, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hv64]
    exact hv
  unfold Goldilocks.ofNat Goldilocks.ofUInt64
  rw [Nat.mod_eq_of_lt hv, dite_eq_left hlt]
  show (v.toUInt64).toNat = v
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hv64]

/-- **The candidate witnesses `0, …, fuel` have distinct bytes** when `fuel < p`. -/
theorem pow_hdist (fuel : ℕ) (hfuel : fuel < Goldilocks.order) :
    ∀ v v', v ≤ fuel → v' ≤ fuel →
      (Goldilocks.ofNat v).pushBytes ByteArray.empty =
        (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v' := by
  intro v v' hv hv' h
  have := congrArg (fun a : Goldilocks => a.val.toNat)
    (Encoding.pushBytes_injective ByteArray.empty h)
  rwa [goldilocks_ofNat_val (by omega), goldilocks_ofNat_val (by omega)] at this

end Witness

/-! ## The law of the `ζ` draw -/

section LawZeta

open ByteZk ChallengerUniform DecodeZk

/-- A good start of the `ζ` draw: not exhausted, a fresh transcript query, a log of at most `M`
entries. -/
def goodZ (M : ℕ) (_ : HidingSalts) (_ : ByteZk.Claims) (x : PreZ) (l : Log ByteAns) : Prop :=
  (zStart x).exhausted = false ∧
    l.dlookup (DomainSep.v6ZkSingle.transcriptInput (zStart x).input) = none ∧ l.length ≤ M

/-- **The law of the `ζ` draw.** -/
theorem lawZ (M : ℕ) :
    LawZ (goodZ M)
      (3 * rejectProb ChallengerState.rejectionFuel + (N3 : ℝ) * (M + N3) / 2 ^ 256) := by
  intro salts cl x l hg φ h0 h1
  obtain ⟨hex, hx, hlen⟩ := hg
  let g : Option GoldilocksExt3 → ℝ := fun r => match r with
    | none => 1 | some e => φ (GoldilocksExt3.toModel e)
  have hg0 : ∀ y, 0 ≤ g y := fun y => by
    rcases y with _ | e
    · exact zero_le_one
    · exact h0 _
  have hg1 : ∀ y, g y ≤ 1 := fun y => by
    rcases y with _ | e
    · exact le_rfl
    · exact h1 _
  have hpt : ∀ (z : GoldilocksExt3 × ChallengerState) (_ : Log ByteAns),
      φ (GoldilocksExt3.toModel z.1) ≤ (if z.2.exhausted then g none else g (some z.1)) := by
    intro z _
    split
    · exact h1 _
    · exact le_rfl
  refine (expect_mono hpt _ _).trans ?_
  have hd := ext3DrawClose DomainSep.v6ZkSingle (zStart x) l rfl hex hx g hg0 hg1
  have he := expect_ext3M_le GoldilocksExt3.toModel PinnedWalk.goldilocksExt3_toModel_injective
    card_fp3Model_real φ h0 (fun r => g (r.map Prod.fst)) (fun _ _ => rfl) le_rfl
    ChallengerState.rejectionFuel 0 [] (fun _ _ => rfl)
  have hm : ((3 * ChallengerState.rejectionFuel : ℕ) : ℝ) *
      (l.length + (3 * ChallengerState.rejectionFuel : ℕ)) / 2 ^ 256 ≤
      (N3 : ℝ) * (M + N3) / 2 ^ 256 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h1 : (l.length : ℝ) ≤ M := by exact_mod_cast hlen
    have h2 : (0 : ℝ) ≤ ((3 * ChallengerState.rejectionFuel : ℕ) : ℝ) := Nat.cast_nonneg _
    unfold N3
    exact mul_le_mul_of_nonneg_left (add_le_add_left h1 _) h2
  beta_reduce at hd
  linarith

end LawZeta

/-! ## The schedule as one word program -/

section Sched

open ByteZk WordProg ChallengerUniform DecodeZk

/-- The column draws, then the opening draws; a failed draw ends the program with `none`. -/
def schedW (n c1 c2 : ℕ) : WordProg (Option (List GoldilocksExt3 × List GoldilocksExt3)) :=
  (manyW n c1).bind fun r => match r with
    | none => .done none
    | some xs => (manyW n c2).bind fun r2 => match r2 with
      | none => .done none
      | some ys => .done (some (xs, ys))

theorem schedW_reads (n c1 c2 : ℕ) :
    (schedW n c1 c2).Reads (c1 * (n + (n + (n + 0))) + (c2 * (n + (n + (n + 0))) + 0)) := by
  refine (manyW_reads n c1).bind fun r => ?_
  rcases r with _ | xs
  · trivial
  · refine (manyW_reads n c2).bind fun r2 => ?_
    rcases r2 with _ | ys <;> trivial

/-- The sample of column and opening challenges given as lists. -/
noncomputable def schedSampleL (kOpen : ℕ) (xs ys : List GoldilocksExt3) :
    (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model) :=
  ((GoldilocksExt3.toModel (xs.getD 0 0), GoldilocksExt3.toModel (xs.getD 1 0)),
    fun b => GoldilocksExt3.toModel (ys.getD b 0))

theorem ideal_mono {α : Type} {F F' : α → ℝ} (h : ∀ a, F a ≤ F' a) :
    ∀ p : WordProg α, ideal F p ≤ ideal F' p
  | .done a => h a
  | .read k => avg_mono fun w => ideal_mono h (k w)

theorem ideal_add_const {α : Type} (F : α → ℝ) (c : ℝ) :
    ∀ p : WordProg α, ideal (fun a => F a + c) p = ideal F p + c
  | .done _ => rfl
  | .read k => by
    show avg (fun w => ideal (fun a => F a + c) (k w)) = avg (fun w => ideal F (k w)) + c
    simp only [ideal_add_const F c]
    rw [avg_add, avg_const]

theorem avgList_const (k : ℕ) (c : ℝ) : avgList k (fun _ => c) = c := avg_const c

theorem avgList_getD (k : ℕ) (Ψ : (Fin k → Fp3Model) → ℝ) (d : Fp3Model) :
    avgList k (fun ys => Ψ fun b => ys.getD b d) = avg Ψ := by
  unfold avgList
  refine congrArg avg (funext fun v => congrArg Ψ (funext fun b => ?_))
  simp

theorem avgList_two (k : ℕ) (Φ : Fp3Model → Fp3Model → ℝ) (d : Fp3Model) :
    avgList (k + 2) (fun xs => Φ (xs.getD 0 d) (xs.getD 1 d)) =
      avg fun p : Fp3Model × Fp3Model => Φ p.1 p.2 := by
  rw [avgList_succ, avg_prod]
  refine congrArg avg (funext fun x => ?_)
  rw [avgList_succ]
  refine congrArg avg (funext fun y => ?_)
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  exact avgList_const k _

/-- **For uniform words the schedule's samples are uniform** up to its failure probability. -/
theorem ideal_schedW_le (n k : ℕ) (kOpen : ℕ)
    (ψ : (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model) → ℝ) (h0 : ∀ a, 0 ≤ ψ a)
    (h1 : ∀ a, ψ a ≤ 1) :
    ideal (fun r => match r with
        | none => 1 | some p => ψ (schedSampleL kOpen p.1 p.2)) (schedW n (k + 2) kOpen) ≤
      avg ψ + 3 * (k + 2 + kOpen) * rejectProb n := by
  have hR := rejectProb_nonneg n
  let Ψ' : Fp3Model → Fp3Model → ℝ := fun a b => avg fun os => ψ ((a, b), os)
  have hΨ0 : ∀ a b, 0 ≤ Ψ' a b := fun a b => le_avg_of_le fun _ => h0 _
  have hΨ1 : ∀ a b, Ψ' a b ≤ 1 := fun a b => avg_le_of_le fun _ => h1 _
  -- the opening draws, given the column draws
  have hin : ∀ xs : List GoldilocksExt3,
      ideal (fun r => match r with
          | none => 1 | some ys => ψ (schedSampleL kOpen xs ys)) (manyW n kOpen) ≤
        Ψ' (GoldilocksExt3.toModel (xs.getD 0 0)) (GoldilocksExt3.toModel (xs.getD 1 0)) +
          3 * kOpen * rejectProb n := by
    intro xs
    have h := ideal_manyW_le n kOpen (fun ys' => ψ ((GoldilocksExt3.toModel (xs.getD 0 0),
      GoldilocksExt3.toModel (xs.getD 1 0)), fun b => ys'.getD b (GoldilocksExt3.toModel 0)))
      (fun _ => h0 _) (fun _ => h1 _)
    rw [avgList_getD kOpen (fun os => ψ ((GoldilocksExt3.toModel (xs.getD 0 0),
      GoldilocksExt3.toModel (xs.getD 1 0)), os)) (GoldilocksExt3.toModel 0)] at h
    refine le_trans (le_of_eq (congrArg (fun F => ideal F (manyW n kOpen))
      (funext fun r => ?_))) h
    rcases r with _ | ys
    · rfl
    · show ψ (schedSampleL kOpen xs ys) = ψ (_, fun b => (ys.map GoldilocksExt3.toModel).getD b _)
      unfold schedSampleL
      simp
  have hstep : ideal (fun r => match r with
      | none => 1 | some p => ψ (schedSampleL kOpen p.1 p.2)) (schedW n (k + 2) kOpen) =
      ideal (fun r => match r with
        | none => 1
        | some xs => ideal (fun r2 => match r2 with
            | none => 1 | some ys => ψ (schedSampleL kOpen xs ys)) (manyW n kOpen))
        (manyW n (k + 2)) := by
    unfold schedW
    rw [ideal_bind]
    refine congrArg (fun F => ideal F (manyW n (k + 2))) (funext fun r => ?_)
    rcases r with _ | xs
    · rfl
    · show ideal _ ((manyW n kOpen).bind _) = _
      rw [ideal_bind]
      refine congrArg (fun F => ideal F (manyW n kOpen)) (funext fun r2 => ?_)
      rcases r2 with _ | ys <;> rfl
  rw [hstep]
  have hmono := ideal_mono (F := fun r => match r with
      | none => 1
      | some xs => ideal (fun r2 => match r2 with
          | none => 1 | some ys => ψ (schedSampleL kOpen xs ys)) (manyW n kOpen))
    (F' := fun r => (match r with
      | none => 1
      | some xs => Ψ' (GoldilocksExt3.toModel (xs.getD 0 0))
          (GoldilocksExt3.toModel (xs.getD 1 0))) + 3 * kOpen * rejectProb n)
    (fun r => by
      rcases r with _ | xs
      · show (1 : ℝ) ≤ 1 + 3 * kOpen * rejectProb n
        have : (0 : ℝ) ≤ 3 * kOpen * rejectProb n := by positivity
        linarith
      · exact hin xs) (manyW n (k + 2))
  rw [ideal_add_const] at hmono
  have h2 := ideal_manyW_le n (k + 2) (fun xs' => Ψ' (xs'.getD 0 (GoldilocksExt3.toModel 0))
    (xs'.getD 1 (GoldilocksExt3.toModel 0))) (fun _ => hΨ0 _ _) (fun _ => hΨ1 _ _)
  rw [avgList_two] at h2
  have h3 : ideal (fun r => match r with
      | none => 1
      | some xs => Ψ' (GoldilocksExt3.toModel (xs.getD 0 0))
          (GoldilocksExt3.toModel (xs.getD 1 0))) (manyW n (k + 2)) =
      ideal (fun r => match r with
        | none => 1
        | some xs => Ψ' ((xs.map GoldilocksExt3.toModel).getD 0 (GoldilocksExt3.toModel 0))
            ((xs.map GoldilocksExt3.toModel).getD 1 (GoldilocksExt3.toModel 0)))
        (manyW n (k + 2)) := by
    refine congrArg (fun F => ideal F (manyW n (k + 2))) (funext fun r => ?_)
    rcases r with _ | xs
    · rfl
    · simp
  rw [h3] at hmono
  have h4 : avg (fun p : Fp3Model × Fp3Model => Ψ' p.1 p.2) = avg ψ := by
    show avg (fun p : Fp3Model × Fp3Model => avg fun os => ψ ((p.1, p.2), os)) = avg ψ
    rw [avg_prod ψ]
  rw [h4] at h2
  refine hmono.trans ((add_le_add h2 (le_refl (3 * (kOpen : ℝ) * rejectProb n))).trans
    (le_of_eq ?_))
  push_cast
  ring

end Sched
/-! ## The law of the schedule -/

section LawSched

open ByteZk WordProg ChallengerUniform DecodeZk

variable (pk : ProvingKey) (alg : HidingAlg) (kOpen : ℕ)

theorem schedSample_mk (xs ys : List GoldilocksExt3) (cw ow : Array GoldilocksExt3) :
    schedSample kOpen (Fri.TensorSchedule.mk xs.toArray ys.toArray cw ow) =
      schedSampleL kOpen xs ys := by
  simp [schedSample, schedSampleL]

/-- **The schedule is the word program `schedW`**, for a test that is `1` on exhausted states. -/
theorem expect_scheduleO_test (s : ChallengerState) (hs : s.exhausted = false) (mw mo : ℕ)
    (ψ : (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model) → ℝ) (l : Log ByteAns) :
    expect (fun sched _ => if sched.2.exhausted then 1 else ψ (schedSample kOpen sched.1))
        (scheduleO .v6ZkSingle s mw mo) l =
      expect (fun q _ => match q.1 with
          | none => 1 | some p => ψ (schedSampleL kOpen p.1 p.2))
        ((schedW ChallengerState.rejectionFuel (Fri.tensorNumChallenges mw)
          (Fri.tensorNumChallenges mo)).run .v6ZkSingle s) l := by
  let Θ1 : List GoldilocksExt3 → ChallengerState → Log ByteAns → ℝ := fun xs s' l' =>
    expect (fun q _ => match q.1 with | none => 1 | some ys => ψ (schedSampleL kOpen xs ys))
      ((manyW ChallengerState.rejectionFuel (Fri.tensorNumChallenges mo)).run .v6ZkSingle s') l'
  have hL : expect (fun sched _ => if sched.2.exhausted then 1 else ψ (schedSample kOpen sched.1))
      (scheduleO .v6ZkSingle s mw mo) l =
      expect (fun p l' => if p.2.exhausted then 1 else Θ1 p.1 p.2 l')
        (sampleExtManyO .v6ZkSingle (Fri.tensorNumChallenges mw) s) l := by
    show expect _ ((sampleExtManyO .v6ZkSingle _ s).bind _) l = _
    rw [expect_bind]
    refine congrArg (fun F => expect F _ l) (funext fun p => funext fun l' => ?_)
    by_cases hp : p.2.exhausted = true
    · obtain ⟨ys, s', h, hs'⟩ := sampleExtManyO_of_exhausted .v6ZkSingle _ p.2 hp
      rw [h, OracleComp.pure_bind, expect_pure]
      simp [hs', hp]
    · have hp' : p.2.exhausted = false := by simpa using hp
      rw [expect_bind]
      simp only [expect_pure, hp', Bool.false_eq_true, ↓reduceIte]
      refine (congrArg (fun F => expect F _ l') (funext fun q => funext fun _ => ?_)).trans
        (expect_sampleExtManyO_test .v6ZkSingle 1 _
          (fun ys _ _ => ψ (schedSampleL kOpen p.1 ys)) p.2 l' hp')
      rw [schedSample_mk]
  rw [hL, expect_sampleExtManyO_test .v6ZkSingle 1 _ Θ1 s l hs]
  show _ = expect _ (((manyW _ _).bind _).run .v6ZkSingle s) l
  rw [WordProg.run_bind, expect_bind]
  refine congrArg (fun F => expect F _ l) (funext fun q => funext fun l' => ?_)
  rcases q with ⟨_ | xs, s'⟩
  · rfl
  · show Θ1 xs s' l' = expect _ (((manyW _ _).bind _).run .v6ZkSingle s') l'
    rw [WordProg.run_bind, expect_bind]
    refine congrArg (fun F => expect F _ l') (funext fun q' => funext fun l'' => ?_)
    rcases q' with ⟨_ | ys, s''⟩ <;> rfl

/-- A good start of the schedule: the state hashes next with a fresh query and is not exhausted,
a log of at most `M` entries, at least two and at most `C1` column draws and `kOpen` opening
draws. -/
def goodS (M C1 : ℕ) (_ : HidingSalts) (_ : ByteZk.Claims) (x : PreZ) (z : Ext × ChallengerState)
    (l : Log ByteAns) : Prop :=
  (sStart pk alg x z).output = [] ∧ (sStart pk alg x z).exhausted = false ∧
    l.dlookup (DomainSep.v6ZkSingle.transcriptInput (sStart pk alg x z).input) = none ∧
    l.length ≤ M ∧ 2 ≤ Fri.tensorNumChallenges (mwOf pk alg x z) ∧
    Fri.tensorNumChallenges (mwOf pk alg x z) ≤ C1 ∧
    Fri.tensorNumChallenges (moOf pk alg x z) = kOpen

/-- **The law of the schedule.** -/
theorem lawS (M C1 : ℕ) :
    LawS pk alg kOpen (goodS pk alg kOpen M C1)
      (3 * ((C1 + kOpen : ℕ) : ℝ) * rejectProb ChallengerState.rejectionFuel +
        (((C1 + kOpen) * N3 : ℕ) : ℝ) * (M + (((C1 + kOpen) * N3 : ℕ) : ℝ)) / 2 ^ 256) := by
  intro salts cl x z l hg ψ h0 h1
  obtain ⟨hout, hex, hx, hlen, hc1, hC1, hc2⟩ := hg
  obtain ⟨k, hk⟩ : ∃ k, Fri.tensorNumChallenges (mwOf pk alg x z) = k + 2 :=
    ⟨Fri.tensorNumChallenges (mwOf pk alg x z) - 2, by omega⟩
  have hpt : ∀ (sched : Fri.TensorSchedule Ext × ChallengerState) (_ : Log ByteAns),
      ψ (schedSample kOpen sched.1) ≤
        (if sched.2.exhausted then 1 else ψ (schedSample kOpen sched.1)) := by
    intro sched _
    split
    · exact h1 _
    · exact le_rfl
  refine (expect_mono hpt _ _).trans ?_
  rw [expect_scheduleO_test kOpen _ hex, hk, hc2]
  have hH0 : ∀ r : Option (List GoldilocksExt3 × List GoldilocksExt3),
      0 ≤ (match r with | none => 1 | some p => ψ (schedSampleL kOpen p.1 p.2)) := fun r => by
    rcases r with _ | p
    · exact zero_le_one
    · exact h0 _
  have hH1 : ∀ r : Option (List GoldilocksExt3 × List GoldilocksExt3),
      (match r with | none => 1 | some p => ψ (schedSampleL kOpen p.1 p.2)) ≤ (1 : ℝ) :=
    fun r => by
      rcases r with _ | p
      · exact le_rfl
      · exact h1 _
  have hR : (schedW ChallengerState.rejectionFuel (k + 2) kOpen).Reads ((C1 + kOpen) * N3) :=
    (schedW_reads ChallengerState.rejectionFuel (k + 2) kOpen).mono
      (by unfold N3 ChallengerState.rejectionFuel; omega)
  have hc := (run_close .v6ZkSingle _ hH0 hH1 _ _ hR).1 _ l hout hx
  have hi := ideal_schedW_le ChallengerState.rejectionFuel k kOpen ψ h0 h1
  have hm : (((C1 + kOpen) * N3 : ℕ) : ℝ) * (l.length + (((C1 + kOpen) * N3 : ℕ) : ℝ)) /
      2 ^ 256 ≤ (((C1 + kOpen) * N3 : ℕ) : ℝ) * (M + (((C1 + kOpen) * N3 : ℕ) : ℝ)) / 2 ^ 256 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h1 : (l.length : ℝ) ≤ M := by exact_mod_cast hlen
    have h2 : (0 : ℝ) ≤ (((C1 + kOpen) * N3 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (add_le_add_left h1 _) h2
  have hRj := rejectProb_nonneg ChallengerState.rejectionFuel
  have hk2 : ((k : ℝ) + 2) ≤ (C1 : ℝ) := by exact_mod_cast (show k + 2 ≤ C1 by omega)
  have hRm : 3 * ((k : ℝ) + 2 + kOpen) * rejectProb ChallengerState.rejectionFuel ≤
      3 * ((C1 + kOpen : ℕ) : ℝ) * rejectProb ChallengerState.rejectionFuel := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [hk2]) hRj
  linarith

end LawSched
/-! ## The law of the first folding challenge -/

section LawPow

open ByteZk ChallengerUniform DecodeZk

variable (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal) (sched : Fri.TensorSchedule Ext)
  (bits fuel : ℕ)

/-- The folding run before any round. -/
def initRun (s : ChallengerState) : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest :=
  { state := s, commits := #[], witnesses := #[], betas := #[], powOk := true }

/-- The folding rounds `1, …, m` from the run `r`. -/
def friRunFrom (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    ℕ → OracleComp ByteAns (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest)
  | 0 => .pure r
  | i + 1 => (friRunFrom r i).bind (friStepO alg salts ch sched bits fuel (i + 1))

/-- **The folding phase is round `0`, then the later rounds.** -/
theorem friRunO_succ (s : ChallengerState) :
    ∀ m, friRunO alg salts ch sched bits fuel s (m + 1) =
      (friStepO alg salts ch sched bits fuel 0 (initRun s)).bind
        (friRunFrom alg salts ch sched bits fuel · m)
  | 0 => (OracleComp.bind_pure _).symm
  | m + 1 => by
    show (friRunO alg salts ch sched bits fuel s (m + 1)).bind _ = _
    rw [friRunO_succ s m, OracleComp.bind_assoc]
    rfl

theorem friStepO_betas (i : ℕ) (r r' : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest)
    (l l' : Log ByteAns) (h : Outcome (friStepO alg salts ch sched bits fuel i r) l r' l') :
    ∃ b, r'.betas = r.betas.push b := by
  obtain ⟨c, l₁, -, h₁⟩ := outcome_bind.mp h
  obtain ⟨pw, l₂, -, h₂⟩ := outcome_bind.mp h₁
  obtain ⟨beta, l₃, -, h₃⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, -⟩ := h₃
  exact ⟨beta.1, rfl⟩

theorem getD_push_zero (a : Array Ext) (b d : Ext) (h : 0 < a.size) :
    (a.push b).getD 0 d = a.getD 0 d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    ite_eq_right h.ne]

/-- The later rounds keep the first folding challenge. -/
theorem friRunFrom_betas (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest)
    (hr : 0 < r.betas.size) :
    ∀ (m : ℕ) (r' : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest)
      (l l' : Log ByteAns),
      Outcome (friRunFrom alg salts ch sched bits fuel r m) l r' l' →
        r'.betas.getD 0 0 = r.betas.getD 0 0 ∧ 0 < r'.betas.size
  | 0, r', l, l', h => by
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, hr⟩
  | m + 1, r', l, l', h => by
    obtain ⟨r₁, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨e1, e2⟩ := friRunFrom_betas r hr m r₁ l l₁ h₁
    obtain ⟨b, hb⟩ := friStepO_betas alg salts ch sched bits fuel _ r₁ r' l₁ l' h₂
    rw [hb, getD_push_zero _ _ _ e2]
    exact ⟨e1, by simp⟩

end LawPow

section LawPowMain

open ByteZk ChallengerUniform DecodeZk

variable (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg)

/-- A good start of the folding phase: the state after the schedule is not exhausted, the
folding schedule has a round, and after round `0`'s commitment (with a log of at most `M`
entries) the proof-of-work check's queries are fresh. -/
def goodP (M : ℕ) (salts : HidingSalts) (_ : ByteZk.Claims) (x : PreZ)
    (z : Ext × ChallengerState) (sched : Fri.TensorSchedule Ext × ChallengerState)
    (l : Log ByteAns) : Prop :=
  sched.2.exhausted = false ∧
    1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk alg x z))).length ∧
    ∀ (c : Digest) (l' : Log ByteAns),
      Outcome (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
        [alg.friRound (mkSR alg x z).ch sched.1 #[] 0] (salts.fri 0)) l c l' →
      l'.length ≤ M ∧
        (pk.pub.sys.fri.commitPowBits = 0 →
          l'.dlookup (DomainSep.v6ZkSingle.transcriptInput
            (sched.2.observe3 (.digest c)).input) = none) ∧
        (0 < pk.pub.sys.fri.commitPowBits → ∀ w, w ≤ fuel →
          l'.dlookup (DomainSep.v6ZkSingle.transcriptInput
            ((sched.2.observe3 (.digest c)).observe3 (.base (Goldilocks.ofNat w))).input) = none)

/-- **The law of the first folding challenge**, for a search fuel below `p`. -/
theorem lawP (M : ℕ) (hfuel : fuel < Goldilocks.order) :
    LawP pk fuel alg (goodP pk fuel alg M)
      (3 * rejectProb ChallengerState.rejectionFuel + (powEB (M + fuel + 1) +
        (fuel + 1) * (((M + (fuel + 1) : ℕ) : ℝ) / 2 ^ 256))) := by
  intro salts cl x z sched l hg φ h0 h1
  obtain ⟨hex, hn, hcm⟩ := hg
  set bits := pk.pub.sys.fri.commitPowBits
  set n := (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk alg x z))).length
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- the test reads only the folding rounds
  have h1' : expect (fun fr _ => φ (GoldilocksExt3.toModel (fr.rounds.betas.getD 0 0)))
      (friRestO pk.pub.sys.fri alg salts (mkSR alg x z).ch fuel (clOf pk alg x z) sched) l =
      expect (fun (rr : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) _ =>
          φ (GoldilocksExt3.toModel (rr.betas.getD 0 0)))
        (friRunO alg salts (mkSR alg x z).ch sched.1 bits fuel sched.2 n) l := by
    show expect _ ((friRunO alg salts (mkSR alg x z).ch sched.1 bits fuel sched.2 n).bind _) l = _
    rw [expect_bind]
    refine expect_congr_of_outcome fun rr l₁ _ => ?_
    refine (expect_congr_of_outcome fun fr l' hfr => ?_).trans (expect_const _ _ _)
    obtain ⟨pq, l₂, -, h₂⟩ := outcome_bind.mp hfr
    obtain ⟨idx, l₃, -, h₃⟩ := outcome_bind.mp h₂
    obtain ⟨rfl, -⟩ := h₃
    rfl
  rw [h1', hm, friRunO_succ, expect_bind]
  -- the later rounds keep `β₀`
  have h2 : ∀ r l₁, Outcome (friStepO alg salts (mkSR alg x z).ch sched.1 bits fuel 0
        (initRun sched.2)) l r l₁ →
      expect (fun rr _ => φ (GoldilocksExt3.toModel (rr.betas.getD 0 0)))
        (friRunFrom alg salts (mkSR alg x z).ch sched.1 bits fuel r m) l₁ =
      φ (GoldilocksExt3.toModel (r.betas.getD 0 0)) := by
    intro r l₁ hr
    obtain ⟨b, hb⟩ := friStepO_betas alg salts (mkSR alg x z).ch sched.1 bits fuel 0 _ r l l₁ hr
    have hsz : 0 < r.betas.size := by rw [hb]; simp
    refine (expect_congr_of_outcome fun rr l' hrr => ?_).trans (expect_const _ _ _)
    rw [(friRunFrom_betas alg salts (mkSR alg x z).ch sched.1 bits fuel r hsz m rr l₁ l' hrr).1]
  rw [expect_congr_of_outcome h2]
  -- round `0`: the commitment, the check, the draw
  let g : Option GoldilocksExt3 → ℝ := fun r => match r with
    | none => 1 | some e => φ (GoldilocksExt3.toModel e)
  have hg0 : ∀ y, 0 ≤ g y := fun y => by
    rcases y with _ | e
    · exact zero_le_one
    · exact h0 _
  have hg1 : ∀ y, g y ≤ 1 := fun y => by
    rcases y with _ | e
    · exact le_rfl
    · exact h1 _
  have he := expect_ext3M_le GoldilocksExt3.toModel PinnedWalk.goldilocksExt3_toModel_injective
    card_fp3Model_real φ h0 (fun r => g (r.map Prod.fst)) (fun _ _ => rfl) le_rfl
    ChallengerState.rejectionFuel 0 [] (fun _ _ => rfl)
  have hpow := powExt3Close .v6ZkSingle bits fuel (pow_hdist fuel hfuel)
  show expect _ ((saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
    [alg.friRound (mkSR alg x z).ch sched.1 #[] 0] (salts.fri 0)).bind _) l ≤ _
  rw [expect_bind]
  refine expect_le_of_outcome fun c l' hc => ?_
  obtain ⟨hlen, hz, hw⟩ := hcm c l' hc
  have hpt : ∀ (r : GoldilocksExt3 × ChallengerState) (_ : Log ByteAns),
      φ (GoldilocksExt3.toModel r.1) ≤ (if r.2.exhausted then g none else g (some r.1)) := by
    intro r _
    split
    · exact h1 _
    · exact le_rfl
  have hb := hpow (sched.2.observe3 (.digest c)) l' rfl hex hz hw g hg0 hg1
  simp only at hb
  have hδ : powEB (l'.length + fuel + 1) +
      (fuel + 1) * (((l'.length + (fuel + 1) : ℕ) : ℝ) / 2 ^ 256) ≤
      powEB (M + fuel + 1) + (fuel + 1) * (((M + (fuel + 1) : ℕ) : ℝ) / 2 ^ 256) := by
    have hl : (l'.length : ℝ) ≤ M := by exact_mod_cast hlen
    unfold powEB
    apply add_le_add
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      push_cast
      linarith
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      push_cast
      linarith
  have := (expect_mono hpt _ _).trans hb
  calc _ = expect (fun r _ => φ (GoldilocksExt3.toModel r.1))
        ((powCheckO .v6ZkSingle bits fuel (sched.2.observe3 (.digest c))).bind fun pw =>
          ByteZk.sampleExt3O .v6ZkSingle pw.2.2) l' := by
        simp only [expect_bind, expect_pure]
        rfl
    _ ≤ _ := by linarith

end LawPowMain
/-! ## The shipped prefix and the stream -/

section Shipped

open ByteZk ChallengerUniform DecodeZk

/-- The error of the `ζ` draw. -/
noncomputable def deltaZ (M : ℕ) : ℝ :=
  3 * rejectProb ChallengerState.rejectionFuel + (N3 : ℝ) * (M + N3) / 2 ^ 256

/-- The error of the schedule. -/
noncomputable def deltaS (kOpen M C1 : ℕ) : ℝ :=
  3 * ((C1 + kOpen : ℕ) : ℝ) * rejectProb ChallengerState.rejectionFuel +
    (((C1 + kOpen) * N3 : ℕ) : ℝ) * (M + (((C1 + kOpen) * N3 : ℕ) : ℝ)) / 2 ^ 256

/-- The error of the first folding challenge. -/
noncomputable def deltaP (fuel M : ℕ) : ℝ :=
  3 * rejectProb ChallengerState.rejectionFuel + (powEB (M + fuel + 1) +
    (fuel + 1) * (((M + (fuel + 1) : ℕ) : ℝ) / 2 ^ 256))

theorem deltaZ_nonneg (M : ℕ) : 0 ≤ deltaZ M := by
  unfold deltaZ
  have := rejectProb_nonneg ChallengerState.rejectionFuel
  have : (0 : ℝ) ≤ (N3 : ℝ) * (M + N3) / 2 ^ 256 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)
  linarith

theorem deltaS_nonneg (kOpen M C1 : ℕ) : 0 ≤ deltaS kOpen M C1 := by
  unfold deltaS
  have := rejectProb_nonneg ChallengerState.rejectionFuel
  have h1 : (0 : ℝ) ≤ 3 * ((C1 + kOpen : ℕ) : ℝ) * rejectProb ChallengerState.rejectionFuel :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) this
  have h2 : (0 : ℝ) ≤ (((C1 + kOpen) * N3 : ℕ) : ℝ) * (M + (((C1 + kOpen) * N3 : ℕ) : ℝ)) /
      2 ^ 256 := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)
  linarith

theorem deltaP_nonneg (fuel M : ℕ) : 0 ≤ deltaP fuel M := by
  unfold deltaP powEB
  have := rejectProb_nonneg ChallengerState.rejectionFuel
  have h1 : (0 : ℝ) ≤ (N3 : ℝ) * ((M + fuel + 1 : ℕ) + N3) / 2 ^ 256 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)
  have h2 : (0 : ℝ) ≤ (fuel + 1) * (((M + (fuel + 1) : ℕ) : ℝ) / 2 ^ 256) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  linarith

/-- **The law of the shipped challenge prefix**, from the freshness of the phase starts. -/
theorem prefixAlgLaw_shipped (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg) (kOpen M C1 : ℕ)
    (hfuel : fuel < Goldilocks.order) {nF H L : ℕ} {Cf : Type} (toC : RunChal → Cf)
    (toAlg : Cf → DecodeZk.AlgSample kOpen) (htoAlg : ∀ c, toAlg (toC c) = algSampleRC kOpen c)
    {εZ εS εP : ℝ} (hεS : 0 ≤ εS) (hεP : 0 ≤ εP)
    (hfZ : FreshZ pk alg (goodZ M) εZ)
    (hfS : FreshS pk alg (goodZ M) (goodS pk alg kOpen M C1) εS)
    (hfP : FreshP pk alg (goodS pk alg kOpen M C1) (goodP pk fuel alg M) εP) :
    PrefixAlgLaw pk fuel alg toC toAlg nF H L
      (deltaZ M + (deltaS kOpen M C1 + deltaP fuel M + εP) + εS + εZ) :=
  prefixAlgLaw_of_phases pk fuel alg kOpen toC toAlg htoAlg _ _ _ (deltaZ_nonneg M)
    (deltaS_nonneg kOpen M C1) (deltaP_nonneg fuel M) hεS hεP (lawZ M) (lawS pk alg kOpen M C1)
    (lawP pk fuel alg M hfuel) hfZ hfS hfP

/-- **The law of the stream run's challenges** (`StreamAlgLaw`), for a prover with at most
`N ≤ B` queries, from the freshness of the phase starts. -/
theorem streamAlgLaw_shipped (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg) (kOpen M C1 : ℕ)
    (hfuel : fuel < Goldilocks.order) {nF H L N B : ℕ} {Cf : Type} (toC : RunChal → Cf)
    (toAlg : Cf → DecodeZk.AlgSample kOpen) (htoAlg : ∀ c, toAlg (toC c) = algSampleRC kOpen c)
    (hQ : ∀ (cl : ByteZk.Claims) (σ : SaltRnd nF H L),
      (hidingSingleProofO pk alg (saltsOf σ) cl fuel).QueryBound N) (hNB : N ≤ B)
    {εZ εS εP : ℝ} (hεS : 0 ≤ εS) (hεP : 0 ≤ εP)
    (hfZ : FreshZ pk alg (goodZ M) εZ)
    (hfS : FreshS pk alg (goodZ M) (goodS pk alg kOpen M C1) εS)
    (hfP : FreshP pk alg (goodS pk alg kOpen M C1) (goodP pk fuel alg M) εP) :
    StreamAlgLaw pk fuel alg toC toAlg nF H L B
      (deltaZ M + (deltaS kOpen M C1 + deltaP fuel M + εP) + εS + εZ) :=
  streamAlgLaw_of_prefixLaw pk fuel alg toC toAlg hQ hNB
    (prefixAlgLaw_shipped pk fuel alg kOpen M C1 hfuel toC toAlg htoAlg hεS hεP hfZ hfS hfP)

/-- **The same law for any reading of the challenges equal to `streamChal`**, such as that of
the memoized prover. -/
theorem streamAlgLaw_of_eq (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg) (kOpen M C1 : ℕ)
    (hfuel : fuel < Goldilocks.order) {nF H L N B : ℕ} {Cf : Type} (toC : RunChal → Cf)
    (toAlg : Cf → DecodeZk.AlgSample kOpen) (htoAlg : ∀ c, toAlg (toC c) = algSampleRC kOpen c)
    (sc : ByteZk.Claims → SaltRnd nF H L → (Fin B → Digest) → RunChal)
    (hsc : ∀ cl σ ω, sc cl σ ω = streamChal pk fuel alg cl σ ω)
    (hQ : ∀ (cl : ByteZk.Claims) (σ : SaltRnd nF H L),
      (hidingSingleProofO pk alg (saltsOf σ) cl fuel).QueryBound N) (hNB : N ≤ B)
    {εZ εS εP : ℝ} (hεS : 0 ≤ εS) (hεP : 0 ≤ εP)
    (hfZ : FreshZ pk alg (goodZ M) εZ)
    (hfS : FreshS pk alg (goodZ M) (goodS pk alg kOpen M C1) εS)
    (hfP : FreshP pk alg (goodS pk alg kOpen M C1) (goodP pk fuel alg M) εP)
    (cl : ByteZk.Claims) (f : DecodeZk.AlgSample kOpen → ℝ) (hf0 : ∀ a, 0 ≤ f a)
    (hf1 : ∀ a, f a ≤ 1) :
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => f (toAlg (toC (sc cl σω.1 σω.2)))) ≤
      avg f + (deltaZ M + (deltaS kOpen M C1 + deltaP fuel M + εP) + εS + εZ) := by
  simp only [hsc]
  exact streamAlgLaw_shipped pk fuel alg kOpen M C1 hfuel toC toAlg htoAlg hQ hNB hεS hεP hfZ
    hfS hfP cl f hf0 hf1

end Shipped

end Cryptix.CertiFRI.Zk.WholeProof
