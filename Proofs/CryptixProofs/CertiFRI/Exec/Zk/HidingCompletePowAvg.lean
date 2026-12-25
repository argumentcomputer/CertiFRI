import CryptixProofs.CertiFRI.Exec.Zk.HidingCompletePow
import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteConcrete
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofResiduals

/-!
# The proof-of-work checks of the completeness experiment

The honest run fails a proof of work only if a check starts outside the invariant `GoodS`, or a
check from `GoodS` fails (`prob_withCount_powCheckMO_fail_le`). The run is cut after every
transcript draw before a check (`prob_not_bind_le_inv`), with the invariant of the folding rounds
`RunOk`: the state is in `GoodS` and every check so far passed. A commitment and absorbing
observations keep `GoodS` (`goodS_carries`), so the cuts pay only the draws ending outside it:
the STARK part (`betaS`), the tensor schedule, and the proof of work and folding challenge of each
round (the bounds of `fri_hsched`, `fri_hrounds`).

The verdict of the verifier is read at the oracle of the final log, against which the memoized
run computes the honest run (`Outcome.run_eq`, `run_starkRunMO`, `run_friOutMO`): `PowOk` there
is the conjunction of the Boolean flags of the memoized FRI part.

## Main results

* `prob_not_runOk_friRunMO`: `n` folding rounds from `GoodS` end outside `RunOk` with
  probability at most `n · (q + βp + ββ)`;
* `prob_not_powOk_phaseFri`: the FRI part fails a check with probability at most
  `βsch + (n · (qc + βp + ββ) + qq)`;
* `prob_not_powOk_prove_le`: `¬ PowOk` at the final oracle implies a failed flag of the run;
* `prob_not_powOk_prove_total`: **for every salt table**, the prover on a key-generation log
  fails a check with probability at most `nR · qc + qq + powLoss |l₀| …`;
* `avg_prob_not_powOk_completeExp`: **averaged over the salts**, the completeness experiment
  fails a check with probability at most `(nR + 1) (1 - 2 ^ -b) ^ fuel + powLoss (treeQ hfix) …`,
  and `powLoss_le_epsFri`: `powLoss m … ≤ epsFri m …`.

The bound holds for every salt table, not only on average: the invariant `GoodS` is anchored in
the log, and its failure after each draw is bounded for every salt table
(`prob_not_goodS_starkRunMO`, `fri_hsched`, `fri_hrounds`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingProverKeyed
open Cryptix.CertiFRI.P3.PowSearch (failRate_nonneg)
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Cuts at the checks -/

section Run

/-- A pure step ends in an invariant that holds of its value. -/
theorem prob_not_withCount_pure {α : Type} (Inv : α → Log ByteAns → Prop) (a : α)
    (l : Log ByteAns) (h : Inv a l) :
    prob (fun q l' => ¬ Inv q.1 l') (withCount (OracleComp.pure a)) l = 0 :=
  prob_eq_zero_of_outcome fun _ _ hq hn => by
    obtain ⟨h1, h2⟩ := outcome_of_withCount hq
    exact hn (by rw [h1, h2]; exact h)

/-- The invariant of the folding rounds: the state is in `GoodS` and every proof of work so far
passed. -/
def RunOk (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) (l : Log ByteAns) :
    Prop :=
  GoodS r.state l ∧ r.powOk = true

/-- **One folding round from `RunOk` ends outside it** with probability at most `q + βp + ββ`: the
commitment keeps `GoodS`, the proof of work fails from `GoodS` with probability at most `q` and
ends outside it with probability at most `βp`, the folding challenge at most `ββ`. -/
theorem prob_not_runOk_friStepMO (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) (l : Log ByteAns)
    {q βp ββ : ℝ} (hq : 0 ≤ q) (hβp : 0 ≤ βp) (hββ : 0 ≤ ββ) (hr : RunOk r l)
    (hfail : ∀ s l', GoodS s l' → prob (fun w _ => w.1.2.1 = false)
      (withCount (powCheckMO .v6ZkSingle bits fuel s)) l' ≤ q)
    (hP : ∀ c l₂, Outcome (withCount (saltedCommitTO .v6ZkSingle saltedExt3EntriesBytes
        [alg.friRound ch sched r.betas i] (salts.fri i))) l c l₂ →
      GoodS (r.state.observe3 (.digest c.1.1)) l₂ →
      prob (fun w l' => ¬ GoodS w.1.2.2 l') (withCount (powCheckMO .v6ZkSingle bits fuel
        (r.state.observe3 (.digest c.1.1)))) l₂ ≤ βp ∧
      ∀ w l₃, Outcome (withCount (powCheckMO .v6ZkSingle bits fuel
          (r.state.observe3 (.digest c.1.1)))) l₂ w l₃ → GoodS w.1.2.2 l₃ →
        prob (fun b l' => ¬ GoodS b.1.2 l') (withCount (sampleExt3O .v6ZkSingle w.1.2.2)) l₃ ≤
          ββ) :
    prob (fun rt l' => ¬ RunOk rt.1.1 l')
      (withCount (friStepMO alg salts ch sched bits fuel i r)) l ≤ (q + βp) + ββ := by
  have h0 : prob (fun c l' => ¬ GoodS (r.state.observe3 (.digest c.1.1)) l')
      (withCount (saltedCommitTO .v6ZkSingle saltedExt3EntriesBytes
        [alg.friRound ch sched r.betas i] (salts.fri i))) l = 0 :=
    prob_eq_zero_of_outcome fun c l' hc hn =>
      hn (goodS_carries.observe3 (goodS_carries.commitTO hr.1 hc) _)
  unfold friStepMO
  refine (prob_not_bind_le_inv _ _ l
    (fun (c : Digest × NodeTable) l' => GoodS (r.state.observe3 (.digest c.1)) l')
    (fun (rt : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable) l' =>
      RunOk rt.1 l') (b := (q + βp) + ββ) (by linarith) ?_).trans (by rw [h0, zero_add])
  intro c l₂ hc hIc
  obtain ⟨hP1, hP2⟩ := hP c l₂ hc hIc
  refine (prob_not_bind_le_inv _ _ l₂
    (fun (w : Goldilocks × Bool × ChallengerState) l' => GoodS w.2.2 l' ∧ w.2.1 = true)
    (fun (rt : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable) l' =>
      RunOk rt.1 l') (b := ββ) hββ ?_).trans (add_le_add ?_ le_rfl)
  · intro w l₃ hw hIw
    refine (prob_not_bind_le_inv _ _ l₃
      (fun (b : Ext × ChallengerState) l' => GoodS b.2 l')
      (fun (rt : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable) l' =>
        RunOk rt.1 l') (b := 0) le_rfl ?_).trans
      (by have := hP2 w l₃ hw hIw.1; linarith)
    intro b l₄ _ hIb
    refine le_of_eq (prob_not_withCount_pure
      (fun (rt : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable) l' =>
        RunOk rt.1 l') _ l₄ ⟨hIb, ?_⟩)
    simp [hr.2, hIw.2]
  · refine (prob_le_add_of_outcome (E₁ := fun w _ => w.1.2.1 = false)
      (E₂ := fun w l' => ¬ GoodS w.1.2.2 l') fun w l' _ hn => ?_).trans
      (add_le_add (hfail _ _ hIc) hP1)
    by_cases hw : w.1.2.1 = true
    · exact Or.inr fun hg => hn ⟨hg, hw⟩
    · exact Or.inl (by simpa using hw)

variable {nF H L : ℕ}

/-- **The folding rounds from `GoodS` end outside `RunOk`** with probability at most
`i · (q + βp + ββ)` after `i` rounds. -/
theorem prob_not_runOk_friRunMO (alg : HidingAlg) (σ : SaltRnd nF H L) (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel : ℕ) (s : ChallengerState) (l : Log ByteAns) (n : ℕ)
    {εpow βp εβ ββ q : ℝ} (hq : 0 ≤ q) (hβp : 0 ≤ βp) (hββ : 0 ≤ ββ) (hs : GoodS s l)
    (hfail : ∀ s l', GoodS s l' → prob (fun w _ => w.1.2.1 = false)
      (withCount (powCheckMO .v6ZkSingle bits fuel s)) l' ≤ q)
    (hR : RoundsGuarded (nF := nF) (H := H) (L := L) alg ch sched bits fuel s l n GoodS
      εpow βp εβ ββ) :
    ∀ i ≤ n, prob (fun rr l' => ¬ RunOk rr.1.1 l')
      (withCount (friRunMO alg (saltsOf σ) ch sched bits fuel s i)) l ≤ i * ((q + βp) + ββ)
  | 0, _ => by
    simp only [Nat.cast_zero, zero_mul]
    exact le_of_eq (prob_not_withCount_pure
      (fun (rr : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest ×
          List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) l' =>
        RunOk rr.1 l') _ l ⟨hs, rfl⟩)
  | i + 1, hi => by
    have IH := prob_not_runOk_friRunMO alg σ ch sched bits fuel s l n hq hβp hββ hs hfail hR i
      (by omega)
    simp only [friRunMO]
    refine (prob_not_bind_le_inv _ _ l
      (fun (rl : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest ×
          List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) l' =>
        RunOk rl.1 l')
      (fun (rr : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest ×
          List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) l' =>
        RunOk rr.1 l') (b := (q + βp) + ββ) (by linarith) ?_).trans
      (by push_cast; linarith)
    intro p l₁ hp hIp
    refine (prob_not_bind_le_inv _ _ l₁
      (fun (rt : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable) l' =>
        RunOk rt.1 l')
      (fun (rr : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest ×
          List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) l' =>
        RunOk rr.1 l') (b := 0) le_rfl ?_).trans ?_
    · intro rt l₂ _ hIt
      exact le_of_eq (prob_not_withCount_pure
        (fun (rr : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest ×
            List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) l' =>
          RunOk rr.1 l') _ l₂ hIt)
    rw [add_zero]
    refine prob_not_runOk_friStepMO alg (saltsOf σ) ch sched bits fuel i p.1.1 l₁ hq hβp hββ
      hIp hfail ?_
    intro c l₂ hc hIc
    obtain ⟨-, hP, hB⟩ := hR i (by omega) σ p l₁ hp σ c l₂ hc hIc
    exact ⟨hP, fun w l₃ hw hIw => (hB w l₃ hw hIw).2⟩

/-- The flags of the proofs of work of a FRI part. -/
def FriPowOk (fo : FriRun) : Prop :=
  fo.rounds.powOk = true ∧ fo.queryPowOk = true

/-- **The FRI part from a schedule state in `GoodS` fails a proof of work** with probability at
most `βsch + (n · (qc + βp + ββ) + qq)`: the schedule ends outside `GoodS` with probability at
most `βsch`, the `n` rounds as in `prob_not_runOk_friRunMO`, and the query proof of work, from
the observed end state of the rounds, fails with probability at most `qq`. -/
theorem prob_not_powOk_phaseFri (pk : ProvingKey) (alg : HidingAlg) (σ : SaltRnd nF H L)
    (fuel : ℕ) (st : StarkRun × NodeTable × NodeTable × NodeTable) (l₁ : Log ByteAns)
    {εpow βp εβ ββ βsch qc qq : ℝ} (hqc : 0 ≤ qc) (hqq : 0 ≤ qq) (hβp : 0 ≤ βp)
    (hββ : 0 ≤ ββ)
    (hfc : ∀ s l', GoodS s l' → prob (fun w _ => w.1.2.1 = false)
      (withCount (powCheckMO .v6ZkSingle pk.pub.sys.fri.commitPowBits fuel s)) l' ≤ qc)
    (hfq : ∀ s l', GoodS s l' → prob (fun w _ => w.1.2.1 = false)
      (withCount (powCheckMO .v6ZkSingle pk.pub.sys.fri.queryPowBits fuel s)) l' ≤ qq)
    (hsched : prob (fun sch l' => ¬ GoodS sch.1.2 l') (withCount (friSchedO pk alg st.1)) l₁ ≤
      βsch)
    (hrounds : ∀ sch l₂, Outcome (withCount (friSchedO pk alg st.1)) l₁ sch l₂ →
      GoodS sch.1.2 l₂ →
      RoundsGuarded (nF := nF) (H := H) (L := L) alg st.1.ch sch.1.1
        pk.pub.sys.fri.commitPowBits fuel sch.1.2 l₂ (friRounds pk alg st.1) GoodS
        εpow βp εβ ββ) :
    prob (fun fo _ => ¬ FriPowOk fo.1.1) (withCount (phaseFri pk alg (saltsOf σ) fuel st)) l₁ ≤
      βsch + (friRounds pk alg st.1 * ((qc + βp) + ββ) + qq) := by
  have hX : 0 ≤ (friRounds pk alg st.1 : ℝ) * ((qc + βp) + ββ) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  simp only [phaseFri, friOutMO]
  refine (prob_not_bind_le_inv _ _ l₁
    (fun (sch : TensorSchedule Ext × ChallengerState) l' => GoodS sch.2 l')
    (fun (fo : FriRun ×
        List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) _ =>
      FriPowOk fo.1)
    (b := friRounds pk alg st.1 * ((qc + βp) + ββ) + qq) (by linarith) ?_).trans
    (add_le_add hsched le_rfl)
  intro sch l₂ hsch hIs
  have hR := hrounds sch l₂ hsch hIs
  refine (prob_not_bind_le_inv _ _ l₂
    (fun (rr : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest ×
        List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) l' =>
      RunOk rr.1 l')
    (fun (fo : FriRun ×
        List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) _ =>
      FriPowOk fo.1) (b := qq) hqq ?_).trans
    (add_le_add (prob_not_runOk_friRunMO alg σ st.1.ch sch.1.1 _ fuel sch.1.2 l₂
      (friRounds pk alg st.1) hqc hβp hββ hIs hfc hR _ le_rfl) le_rfl)
  intro rr l₃ _ hIr
  refine (prob_not_bind_le_inv _ _ l₃
    (fun (pq : Goldilocks × Bool × ChallengerState) _ => pq.2.1 = true)
    (fun (fo : FriRun ×
        List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) _ =>
      FriPowOk fo.1) (b := 0) le_rfl ?_).trans ?_
  · intro pq l₄ _ hIq
    refine prob_not_bind_le _ _ l₄
      (fun (fo : FriRun ×
          List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) _ =>
        FriPowOk fo.1) le_rfl fun _ l₅ _ => le_of_eq ?_
    exact prob_not_withCount_pure
      (fun (fo : FriRun ×
          List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) _ =>
        FriPowOk fo.1) _ l₅ ⟨hIr.2, hIq⟩
  rw [add_zero]
  refine le_trans (prob_mono (fun pq _ h => by simpa using h) _ _)
    (hfq _ _ (goodS_carries.obs _ hIr.1))

end Run

/-! ## The flags of the run at the final oracle -/

section Link

/-- **A failed check at the final oracle is a failed flag of the memoized run**: against the
oracle of the final log, the memoized STARK and FRI parts compute the honest ones. -/
theorem prob_not_powOk_prove_le (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable) (l₀ : Log ByteAns) :
    prob (fun _ l => ¬ HidingComplete.PowOk (logOracle l) pk alg salts claims fuel)
        (hidingSingleProveMOWith pk alg salts claims fuel fx) l₀ ≤
      prob (fun fo _ => ¬ FriPowOk fo.1)
        ((starkRunMO pk alg salts claims).bind (phaseFri pk alg salts fuel)) l₀ := by
  unfold hidingSingleProveMOWith
  rw [prob_bind_pure]
  simp only [hidingSingleProofMOWith]
  unfold phaseFri
  rw [prob_bind, prob_bind]
  refine expect_mono_of_outcome fun st l₁ hst => ?_
  refine prob_bind_le_prob fun fo l₂ b l₃ hfo hb hE hfl => hE ?_
  have hG : ∀ x y, l₃.dlookup x = some y → logOracle l₃ x = y :=
    fun _ _ hxy => Log.toFun_of_dlookup _ hxy
  have hst' := hst.run_eq (f := logOracle l₃) fun x y h =>
    hG x y (dlookup_of_prefix h (hfo.prefix.trans hb.prefix))
  have hs1 : starkRun (logOracle l₃) pk alg salts claims = st.1 := by
    rw [← (run_starkRunMO (logOracle l₃) pk alg salts claims).1, hst']
  have hfo' := hfo.run_eq (f := logOracle l₃) fun x y h => hG x y (dlookup_of_prefix h hb.prefix)
  have hf1 : friOut (logOracle l₃) pk.pub.sys.fri alg salts st.1.ch fuel
      (claimsOfRun pk.pub st.1 (alg.opened st.1.ch)) st.1.state = fo.1 := by
    rw [← (run_friOutMO (logOracle l₃) pk.pub.sys.fri alg salts st.1.ch fuel _ _).1, hfo']
  simp only [HidingComplete.PowOk, HidingProver.honestFri, HidingProver.honestClaims]
  rw [hs1, hf1]
  exact hfl

/-- The probability of an event of the completeness experiment is at most a bound on it after
every outcome of key generation. -/
theorem prob_completeExp_le (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    (pkOf : Digest → ProvingKey) (algOf : Digest → HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) (E : (DomainSep.KeyedInput → Digest) → Digest → Prop) {B : ℝ}
    (h : ∀ dt l₀, Outcome (keygenTableOf ms) [] dt l₀ →
      prob (fun _ l => E (logOracle l) dt.1)
        (hidingSingleProveMOWith (pkOf dt.1) (algOf dt.1) salts claims fuel dt.2) l₀ ≤ B) :
    prob (fun x l => HidingComplete.AtLog E x l)
      (HidingComplete.completeExp ms pkOf algOf salts claims fuel) [] ≤ B := by
  unfold HidingComplete.completeExp
  refine prob_bind_le fun dt l₀ hdt => ?_
  rw [prob_bind_pure]
  exact h dt l₀ hdt

end Link

/-! ## The bound -/

section Bound

variable {nF H L : ℕ}

/-- The draws ending outside `GoodS` before a check: the STARK part, the tensor schedule, and the
proof of work and folding challenge of each of `nR` rounds. -/
noncomputable def powLoss (m h hF nR TS fuel : ℕ) : ℝ :=
  betaS m h + (qBnd (TS * extQ) (m + (3 * treeQ h + 4 * extQ)) +
      schedEx TS (m + (3 * treeQ h + 4 * extQ))) +
    nR * (qBnd (8 * fuel + 8) (friM m h hF TS nR fuel) +
      (qBnd extQ (friM m h hF TS nR fuel) + epsX (friM m h hF TS nR fuel)))

theorem betaS_mono {m m' : ℕ} (h : ℕ) (hm : m ≤ m') : betaS m h ≤ betaS m' h := by
  unfold betaS
  have := epsD_mono (show m + treeQ h ≤ m' + treeQ h by omega)
  have := epsD_mono (show m + treeQ h + extQ ≤ m' + treeQ h + extQ by omega)
  have := epsD_mono (show m + (2 * treeQ h + 2 * extQ) ≤ m' + (2 * treeQ h + 2 * extQ) by omega)
  have := epsD_mono (show m + (3 * treeQ h + 3 * extQ) ≤ m' + (3 * treeQ h + 3 * extQ) by omega)
  linarith

theorem powLoss_mono {m m' : ℕ} (h hF nR TS fuel : ℕ) (hm : m ≤ m') :
    powLoss m h hF nR TS fuel ≤ powLoss m' h hF nR TS fuel := by
  unfold powLoss
  have hF' : friM m h hF TS nR fuel ≤ friM m' h hF TS nR fuel := by
    unfold friM
    omega
  have e1 := betaS_mono h hm
  have e2 := qBnd_mono2 (le_refl (TS * extQ))
    (show m + (3 * treeQ h + 4 * extQ) ≤ m' + (3 * treeQ h + 4 * extQ) by omega)
  have e3 : schedEx TS (m + (3 * treeQ h + 4 * extQ)) ≤
      schedEx TS (m' + (3 * treeQ h + 4 * extQ)) := schedEx_mono le_rfl (by omega)
  have e4 := qBnd_mono2 (le_refl (8 * fuel + 8)) hF'
  have e5 := qBnd_mono2 (le_refl extQ) hF'
  have e6 := epsX_mono hF'
  have e7 := mul_le_mul_of_nonneg_left (show qBnd (8 * fuel + 8) (friM m h hF TS nR fuel) +
      (qBnd extQ (friM m h hF TS nR fuel) + epsX (friM m h hF TS nR fuel)) ≤
    qBnd (8 * fuel + 8) (friM m' h hF TS nR fuel) +
      (qBnd extQ (friM m' h hF TS nR fuel) + epsX (friM m' h hF TS nR fuel)) by linarith)
    (Nat.cast_nonneg (α := ℝ) nR)
  linarith

/-- **The loss of the checks is part of the FRI freshness error.** -/
theorem powLoss_le_epsFri (m h LSF NNF hF nR TS fuel q : ℕ) :
    powLoss m h hF nR TS fuel ≤ epsFri m h LSF NNF hF nR TS fuel q := by
  unfold powLoss epsFri
  generalize friM m h hF TS nR fuel = F
  have kS : (0 : ℝ) ≤ (LSF : ℝ) * ((F : ℝ) / Fintype.card Wire.Salt) := by positivity
  have kD : (0 : ℝ) ≤ (NNF : ℝ) * ((F : ℝ) / Fintype.card Digest) := by positivity
  have := qBnd_nonneg (TS * extQ) (m + (3 * treeQ h + 4 * extQ))
  have := qBnd_nonneg (8 * fuel + 8) F
  have := qBnd_nonneg extQ F
  have := qBnd_nonneg (8 * q) (F + (8 * fuel + 8))
  have e : (nR : ℝ) * (qBnd (8 * fuel + 8) F + (qBnd extQ F + epsX F)) ≤
      nR * ((LSF : ℝ) * ((F : ℝ) / Fintype.card Wire.Salt) +
        (NNF : ℝ) * ((F : ℝ) / Fintype.card Digest) +
        ((qBnd (8 * fuel + 8) F + qBnd (8 * fuel + 8) F) +
          (qBnd extQ F + (qBnd extQ F + epsX F)))) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

/-- The failure rate of `fuel` candidates grows with the difficulty. -/
theorem failRate_pow_mono {bits b : ℕ} (fuel : ℕ) (h : bits ≤ b) :
    (1 - 1 / 2 ^ bits : ℝ) ^ fuel ≤ (1 - 1 / 2 ^ b) ^ fuel := by
  refine pow_le_pow_left₀ (failRate_nonneg bits) ?_ fuel
  have : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ bits :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  linarith

/-- **The prover on a key-generation log fails a proof of work** with probability at most
`nR · qc + qq + powLoss |l₀| …`, for every salt table: `qc`, `qq` the failure rates of `fuel`
candidates at the commit and query difficulties. -/
theorem prob_not_powOk_prove_total (pk : ProvingKey) (alg : HidingAlg) (claims : Claims)
    (fuel : ℕ) (σ : SaltRnd nF H L) (fx : NodeTable) (l₀ : Log ByteAns)
    {h LS NN hF LSF NNF nR TS : ℕ} (hfuel : fuel < Goldilocks.order)
    (hbc : pk.pub.sys.fri.commitPowBits ≤ 64) (hbq : pk.pub.sys.fri.queryPowBits ≤ 64)
    (hT : StarkTreesOk alg H L h LS NN) (hTF : FriTreesOk alg H L hF LSF NNF)
    (hshape : ∀ st : StarkRun, friRounds pk alg st ≤ nR ∧
      tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) +
        tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
          (claimShape (friClaims pk alg st))) ≤ TS)
    (hsh : ∀ st : StarkRun,
      2 ≤ tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) ∧
        (claimValues (friClaims pk alg st)).toList ≠ [])
    (hl₀ : NoTranscript l₀) :
    prob (fun _ l => ¬ HidingComplete.PowOk (logOracle l) pk alg (saltsOf σ) claims fuel)
        (hidingSingleProveMOWith pk alg (saltsOf σ) claims fuel fx) l₀ ≤
      nR * (1 - 1 / 2 ^ pk.pub.sys.fri.commitPowBits : ℝ) ^ fuel +
        (1 - 1 / 2 ^ pk.pub.sys.fri.queryPowBits : ℝ) ^ fuel + powLoss l₀.length h hF nR TS fuel := by
  set qc : ℝ := (1 - 1 / 2 ^ pk.pub.sys.fri.commitPowBits : ℝ) ^ fuel with hqc
  set qq : ℝ := (1 - 1 / 2 ^ pk.pub.sys.fri.queryPowBits : ℝ) ^ fuel with hqq
  set F := friM l₀.length h hF TS nR fuel with hFdef
  set βsch : ℝ := qBnd (TS * extQ) (l₀.length + (3 * treeQ h + 4 * extQ)) +
    schedEx TS (l₀.length + (3 * treeQ h + 4 * extQ)) with hβsch
  set βp : ℝ := qBnd (8 * fuel + 8) F with hβp
  set ββ : ℝ := qBnd extQ F + epsX F with hββ
  have hqc0 : 0 ≤ qc := pow_nonneg (failRate_nonneg _) _
  have hqq0 : 0 ≤ qq := pow_nonneg (failRate_nonneg _) _
  have hβp0 : 0 ≤ βp := qBnd_nonneg _ _
  have hββ0 : 0 ≤ ββ := add_nonneg (qBnd_nonneg _ _) (epsX_nonneg _)
  have hdist := pow_hdist fuel hfuel
  refine (prob_not_powOk_prove_le pk alg (saltsOf σ) claims fuel fx l₀).trans ?_
  refine le_trans (le_of_eq (prob_withCount_fst
    (fun (fo : FriRun ×
        List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) _ =>
      ¬ FriPowOk fo.1) _ _).symm) ?_
  refine (prob_not_bind_le_inv _ _ l₀
    (fun (st : StarkRun × NodeTable × NodeTable × NodeTable) l' =>
      GoodS (friSchedState pk alg st.1) l')
    (fun (fo : FriRun ×
        List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) _ =>
      FriPowOk fo.1) (b := βsch + (nR * ((qc + βp) + ββ) + qq)) (by
        have : 0 ≤ βsch := add_nonneg (qBnd_nonneg _ _) (schedEx_nonneg _ _)
        have : 0 ≤ (nR : ℝ) * ((qc + βp) + ββ) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith) ?_).trans ?_
  · intro a l₁ ha hIa
    have hn : (friRounds pk alg a.1.1 : ℝ) ≤ nR := by exact_mod_cast (hshape a.1.1).1
    refine (prob_not_powOk_phaseFri pk alg σ fuel a.1 l₁ hqc0 hqq0 hβp0 hββ0
      (fun s l' hs => prob_withCount_powCheckMO_fail_le hbc hs hdist)
      (fun s l' hs => prob_withCount_powCheckMO_fail_le hbq hs hdist)
      (fri_hsched pk alg claims l₀ hT (fun st => (hshape st).2) hsh σ a l₁ ha hIa).2
      (fun sch l₂ hsch hIs => fri_hrounds pk alg claims fuel l₀ hfuel hT hTF hshape σ a l₁ ha
        hIa sch l₂ hsch hIs)).trans ?_
    have := mul_le_mul_of_nonneg_right hn (show 0 ≤ (qc + βp) + ββ by linarith)
    linarith
  · have hS : prob (fun a l' => ¬ GoodS (friSchedState pk alg a.1.1) l')
        (withCount (starkRunMO pk alg (saltsOf σ) claims)) l₀ ≤ betaS l₀.length h :=
      le_trans (prob_mono (fun a l' hn hI => hn (goodS_carries.obs _ hI)) _ _)
        (prob_not_goodS_starkRunMO pk alg claims l₀ hT hl₀ σ)
    refine (add_le_add hS le_rfl).trans (le_of_eq ?_)
    unfold powLoss
    ring

section Experiment

variable (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    (pkOf : Digest → ProvingKey) (algOf : Digest → HidingAlg) (claims : Claims) (fuel : ℕ)
    {hfix h LS NN hF LSF NNF nR TS b : ℕ} (hfuel : fuel < Goldilocks.order) (hb : b ≤ 64)
    (hbc : ∀ d, (pkOf d).pub.sys.fri.commitPowBits ≤ b)
    (hbq : ∀ d, (pkOf d).pub.sys.fri.queryPowBits ≤ b)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix)
    (hT : ∀ d, StarkTreesOk (algOf d) H L h LS NN)
    (hTF : ∀ d, FriTreesOk (algOf d) H L hF LSF NNF)
    (hshape : ∀ d, ∀ st : StarkRun, friRounds (pkOf d) (algOf d) st ≤ nR ∧
      tensorNumChallenges (maxWidth (claimShape (friClaims (pkOf d) (algOf d) st))) +
        tensorNumChallenges (maxOpeningsPerHeight (pkOf d).pub.sys.fri.logBlowup
          (claimShape (friClaims (pkOf d) (algOf d) st))) ≤ TS)
    (hsh : ∀ d, ∀ st : StarkRun,
      2 ≤ tensorNumChallenges (maxWidth (claimShape (friClaims (pkOf d) (algOf d) st))) ∧
        (claimValues (friClaims (pkOf d) (algOf d) st)).toList ≠ [])

include hfuel hb hbc hbq hh hT hTF hshape hsh

/-- For each salt table, the generated-key experiment fails a grinding check with probability
at most the search failure term plus `powLoss`. For the honest engine `engOf`, this bounds
the `PowFailBound` term of hiding single-proof completeness. -/
theorem prob_not_powOk_completeExp (σ : SaltRnd nF H L) :
    prob (fun x l => ¬ HidingComplete.AtLog (fun G d =>
          HidingComplete.PowOk G (pkOf d) (algOf d) (saltsOf σ) claims fuel) x l)
        (HidingComplete.completeExp ms pkOf algOf (saltsOf σ) claims fuel) [] ≤
      (nR + 1) * (1 - 1 / 2 ^ b : ℝ) ^ fuel + powLoss (treeQ hfix) h hF nR TS fuel := by
  refine prob_completeExp_le ms pkOf algOf (saltsOf σ) claims fuel
    (fun G d => ¬ HidingComplete.PowOk G (pkOf d) (algOf d) (saltsOf σ) claims fuel)
    fun dt l₀ hdt => ?_
  have hl₀ := keygenTableOf_nonT_nil ms hdt
  have hlen : l₀.length ≤ treeQ hfix := by
    have := hdt.length_le ((qb_nodeFromTO .v6ZkBatch saltedEntriesBytes ms _ 0 0).mono
      (nodeQ_le_treeQ hh))
    simpa using this
  refine (prob_not_powOk_prove_total (pkOf dt.1) (algOf dt.1) claims fuel σ dt.2 l₀ hfuel
    ((hbc _).trans hb) ((hbq _).trans hb) (hT _) (hTF _) (hshape _) (hsh _) hl₀).trans ?_
  have e1 := failRate_pow_mono fuel (hbc dt.1)
  have e2 := failRate_pow_mono fuel (hbq dt.1)
  have e3 := mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg (α := ℝ) nR)
  have e4 := powLoss_mono h hF nR TS fuel hlen
  have e5 : ((nR : ℝ) + 1) * (1 - 1 / 2 ^ b : ℝ) ^ fuel =
      nR * (1 - 1 / 2 ^ b : ℝ) ^ fuel + (1 - 1 / 2 ^ b : ℝ) ^ fuel := by ring
  linarith

/-- **Averaged over the salts, the completeness experiment fails a proof of work** with
probability at most `(nR + 1) (1 - 2 ^ -b) ^ fuel + powLoss (treeQ hfix) …`, on keys whose
difficulties are at most `b ≤ 64`, `hfix` a bound on the height of the fixed tree. -/
theorem avg_prob_not_powOk_completeExp :
    avg (fun σ : SaltRnd nF H L =>
      prob (fun x l => ¬ HidingComplete.AtLog (fun G d =>
          HidingComplete.PowOk G (pkOf d) (algOf d) (saltsOf σ) claims fuel) x l)
        (HidingComplete.completeExp ms pkOf algOf (saltsOf σ) claims fuel) []) ≤
      (nR + 1) * (1 - 1 / 2 ^ b : ℝ) ^ fuel + powLoss (treeQ hfix) h hF nR TS fuel :=
  avg_le_of_le fun σ =>
    prob_not_powOk_completeExp ms pkOf algOf claims fuel hfuel hb hbc hbq hh hT hTF hshape hsh σ

end Experiment

end Bound

end Cryptix.CertiFRI.Zk.WholeProof
