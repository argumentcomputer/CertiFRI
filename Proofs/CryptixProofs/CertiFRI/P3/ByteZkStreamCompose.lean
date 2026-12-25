import CryptixProofs.CertiFRI.Exec.Zk.WholeProofBase

/-!
# The law of the stream run's challenges, reduced to the challenge prefix of the lazy run

`StreamAlgLaw` (`Exec/Zk/WholeProofZk.lean`) bounds the law of the algebraic sample of the
challenges `streamChal` that the honest single prover draws on a uniform answer stream. This
file reduces it to the lazily sampled run of the part of the prover that draws the challenges.

## The challenge prefix

`chalPrefixO pk alg salts cl fuel` runs the STARK part (`starkRunO`: commitments, `β`, `γ`, `α`,
`ζ`) and the FRI part (`friOutO`: the batching schedule, the folding rounds with their
proof-of-work checks and folding challenges, the final proof of work and the query indices) of
`hidingSingleProofO`, and returns them; `chalOfPair` reads the challenges `RunChal` from them.

* `runChalOf_eq_run`: against every oracle, the challenges of the honest run are those of the
  prefix.
* `expect_runPrefix`: for a computation that starts with a prefix, the expectation of a function
  of the prefix's result against the oracle of the final log is the expectation over the prefix
  alone (the rest of the computation only adds entries to the log).
* `streamAlgLaw_of_prefixLaw` (proved): `StreamAlgLaw` follows from `PrefixAlgLaw`, the same
  bound for the lazily sampled prefix, when the prover makes at most `N ≤ B` queries
  (`expect_eq_avg_progRun`, `expect_runPrefix`).

## The algebraic sample of the challenges

`algSampleRC kOpen c` reads from the challenges `c` the sample of `DecodeZk.AlgSample kOpen`:
`ζ`, the first two column challenges and the first `kOpen` opening challenges of the batching
schedule, and the first folding challenge, each through `GoldilocksExt3.toModel`.

## What remains

`PrefixAlgLaw` at `toAlg ∘ toC = algSampleRC kOpen`, with `δ = chainBad nT + rejBad nBase`. Each
of these challenges is an extension draw of the byte challenger (`sampleExt3O`), from a state
that hashes next after an observation (`ζ`, the first draws of the schedule) or from the words a
digest leaves (the later draws of the schedule, and `β₀`, drawn after the proof-of-work check).
The draws from a state that hashes next with a fresh query are close to uniform by
`ByteZk.ext3DrawClose` (`P3/ByteZkStreamLaw.lean`); `β₀` reads the digest the proof-of-work
search selected, whose later words are uniform because the search reads only its first word
(`PowExt3Close`). The joint law follows by a hybrid over the draws, each conditional on the run
before it, with the freshness of every transcript query of the run.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.ByteZk (progRun expect_eq_avg_progRun)
open Cryptix.CertiFRI.Zk.HidingProver

/-! ## The challenge prefix -/

section Prefix

/-- **The part of the honest single prover that draws the challenges**: the STARK part and the
FRI part, through the oracle. -/
def chalPrefixO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts) (cl : ByteZk.Claims)
    (fuel : ℕ) : OracleComp ByteAns (StarkRun × FriRun) :=
  (starkRunO pk alg salts cl).bind fun sr =>
    (friOutO pk.pub.sys.fri alg salts sr.ch fuel (claimsOfRun pk.pub sr (alg.opened sr.ch))
      sr.state).bind fun fr => .pure (sr, fr)

/-- The challenges of a run of the prefix. -/
def chalOfPair (p : StarkRun × FriRun) : RunChal :=
  ⟨p.1.ch, p.2.sched, p.2.rounds.betas, p.2.indices⟩

/-- **The challenges of the honest run are those of the prefix**, against every oracle. -/
theorem runChalOf_eq_run (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey)
    (alg : HidingAlg) (salts : HidingSalts) (cl : ByteZk.Claims) (fuel : ℕ) :
    runChalOf G pk alg salts cl fuel = chalOfPair ((chalPrefixO pk alg salts cl fuel).run G) := by
  simp only [chalPrefixO, OracleComp.run_bind, run_starkRunO, run_friOutO, OracleComp.run_pure]
  rfl

/-- **A function of the prefix's result against the final log** has, over a computation that
starts with the prefix, the expectation of the function over the prefix alone. -/
theorem expect_runPrefix {β γ δ : Type} (c : OracleComp ByteAns δ) (A : OracleComp ByteAns β)
    (B : β → OracleComp ByteAns γ) {Rest : β → γ → OracleComp ByteAns δ}
    (hc : c = A.bind fun b => (B b).bind fun g => Rest b g) (F : β × γ → ℝ) (l : Log ByteAns) :
    expect (fun _ P => F ((A.bind fun b => (B b).bind fun g => .pure (b, g)).run (logOracle P)))
        c l =
      expect (fun p _ => F p) (A.bind fun b => (B b).bind fun g => .pure (b, g)) l := by
  have hc' : c = (A.bind fun b => (B b).bind fun g =>
      (.pure (b, g) : OracleComp ByteAns (β × γ))).bind fun p => Rest p.1 p.2 := by
    rw [hc, OracleComp.bind_assoc]
    refine congrArg _ (funext fun b => ?_)
    rw [OracleComp.bind_assoc]
    rfl
  rw [hc', expect_bind]
  refine expect_congr_of_outcome fun p P₁ hp => ?_
  rw [← expect_const (F p) (Rest p.1 p.2) P₁]
  refine expect_congr_of_outcome fun d P hP => ?_
  have hrun : (A.bind fun b => (B b).bind fun g =>
      (.pure (b, g) : OracleComp ByteAns (β × γ))).run (logOracle P) = p := by
    refine hp.run_eq fun x y hxy => ?_
    exact Log.toFun_of_dlookup _ (dlookup_of_prefix hxy hP.prefix)
  rw [hrun]

end Prefix

/-! ## The stream law from the law of the prefix -/

section Law

variable {nF H L : ℕ} {Cf : Type}

/-- **The law of the algebraic sample of the lazily sampled challenge prefix**: for every claims
and every test `f` with values in `[0, 1]`, averaged over the salts, the expectation of `f` at
the algebraic sample of the prefix's challenges is at most its uniform average plus `δ`. -/
def PrefixAlgLaw {kOpen : ℕ} (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (toC : RunChal → Cf) (toAlg : Cf → DecodeZk.AlgSample kOpen) (nF H L : ℕ) (δ : ℝ) : Prop :=
  ∀ (cl : ByteZk.Claims) (f : DecodeZk.AlgSample kOpen → ℝ), (∀ a, 0 ≤ f a) → (∀ a, f a ≤ 1) →
    avg (fun σ : SaltRnd nF H L => expect (fun p _ => f (toAlg (toC (chalOfPair p))))
      (chalPrefixO pk dummy (saltsOf σ) cl fuel) []) ≤ avg f + δ

/-- **`StreamAlgLaw` from the law of the lazily sampled prefix**, for a prover with at most
`N ≤ B` queries. -/
theorem streamAlgLaw_of_prefixLaw {kOpen : ℕ} (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (toC : RunChal → Cf) (toAlg : Cf → DecodeZk.AlgSample kOpen) {N B : ℕ} {δ : ℝ}
    (hQ : ∀ (cl : ByteZk.Claims) (σ : SaltRnd nF H L),
      (hidingSingleProofO pk dummy (saltsOf σ) cl fuel).QueryBound N) (hNB : N ≤ B)
    (hlaw : PrefixAlgLaw pk fuel dummy toC toAlg nF H L δ) :
    StreamAlgLaw pk fuel dummy toC toAlg nF H L B δ := by
  intro cl f hf0 hf1
  rw [avg_prod]
  refine le_trans (le_of_eq (congrArg avg (funext fun σ => ?_))) (hlaw cl f hf0 hf1)
  have h := (expect_eq_avg_progRun
    (fun (_ : Wire.ZkShardProof) (P : Log ByteAns) =>
      f (toAlg (toC (runChalOf (logOracle P) pk dummy (saltsOf σ) cl fuel))))
    (hidingSingleProofO pk dummy (saltsOf σ) cl fuel) N B (hQ cl σ) hNB []).symm
  refine h.trans ?_
  simp only [runChalOf_eq_run]
  exact expect_runPrefix _ (starkRunO pk dummy (saltsOf σ) cl)
    (fun sr => friOutO pk.pub.sys.fri dummy (saltsOf σ) sr.ch fuel
      (claimsOfRun pk.pub sr (dummy.opened sr.ch)) sr.state) rfl
    (fun p => f (toAlg (toC (chalOfPair p)))) []

end Law

/-! ## The algebraic sample of the challenges -/

/-- The algebraic sample of the challenges: `ζ`, the first two column challenges, the first
`kOpen` opening challenges and the first folding challenge, read in `Fp3Model`. -/
noncomputable def algSampleRC (kOpen : ℕ) (c : RunChal) : DecodeZk.AlgSample kOpen :=
  (GoldilocksExt3.toModel c.stark.zeta,
    (GoldilocksExt3.toModel (c.sched.colChallenges.getD 0 0),
      GoldilocksExt3.toModel (c.sched.colChallenges.getD 1 0)),
    fun b => GoldilocksExt3.toModel (c.sched.openChallenges.getD b 0),
    GoldilocksExt3.toModel (c.betas.getD 0 0))

/-! ## The draw after the proof-of-work check -/

open ChallengerUniform in
/-- **The extension draw after a proof-of-work check is close to uniform.** From a state that
is not exhausted, with a log of `m` entries in which the queries the check makes are fresh (the
state itself when `bits = 0`, the state after each candidate witness `w ≤ fuel` otherwise), the
proof-of-work search (`powCheckO`) followed by an extension draw from the state it leaves gives
the draw the law of `ext3M` over fresh uniform words, up to `δ m`: the search reads only the
first word of each digest it tries, so the later words of the selected digest are uniform. -/
def PowExt3Close (sep : DomainSep) (bits fuel : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ (s : ChallengerState) (l : Log ByteAns), s.output = [] → s.exhausted = false →
    (bits = 0 → l.dlookup (sep.transcriptInput s.input) = none) →
    (0 < bits → ∀ w, w ≤ fuel →
      l.dlookup (sep.transcriptInput (s.observe3 (.base (Goldilocks.ofNat w))).input) = none) →
    ∀ g : Option GoldilocksExt3 → ℝ, (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
      expect (fun r _ => if r.2.exhausted then g none else g (some r.1))
          ((powCheckO sep bits fuel s).bind fun pw => ByteZk.sampleExt3O sep pw.2.2) l ≤
        expect (fun r _ => g (r.map Prod.fst)) (ext3M ChallengerState.rejectionFuel 0) [] +
          δ l.length

end Cryptix.CertiFRI.Zk.WholeProof
