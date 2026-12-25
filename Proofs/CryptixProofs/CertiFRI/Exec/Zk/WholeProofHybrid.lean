import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoQuery
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofMaskFloor
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoGood

/-!
# The whole prover, the simulator and the hybrid step

The objects of whole-proof zero knowledge (`WholeProofZk.lean`) and the hybrid argument that
compares the prover with the simulator.

## The statement, the witness, the prover

* `KStmt`: the claims and the node table `fx` of the key (key generation keeps the digest of
  every node of the fixed tree, `HidingProverKeyed.keygenTableOf`).
* `WitBG n w P`: the traces and initial accumulators of the batch model **at every pair of
  stage-2 challenges** `(β, γ)`, read in `Fp3Model`: the lookup columns and their accumulators are
  computed from `(β, γ)`. `witAt wt c` is the witness at the `(β, γ)` of the run challenges `c`.
* `wholeProve`: the bytes of the memoized prover (`hidingSingleProveMOWith`) on the algebraic
  part `algOf wt r`, the salt tapes `saltsOf σ` and the table `fx`. It computes every value once
  and reads the fixed tree from the table, so its programmed runs are fresh except with small
  probability (`realFresh_of_shape`), unlike the unmemoized prover
  (`not_progFresh_hidingSingleProofO`).

## A circuit per challenge record

The numerator of a circuit of the shipped batch reads the challenges drawn before `ζ` and the
lookup sum of the claims: the lookup terms carry `β`, `γ` and the claims' accumulator, and the
constraints are combined with powers of `α`. One circuit for all records cannot describe the
honest prover. The record map `toC cl c` reads the claims `cl` and the run challenges `c`, and
`circOf C₀ NumOf x` is the base circuit `C₀` (heights `N`, generators `g`, layers, mask layer,
denominators, basis) with the numerators `NumOf x`. The prover's randomness `Rand C₀ WR`
depends on the shape only, so it is the randomness of every `circOf C₀ NumOf x`; the decoding
`dec x`, the view maps `V x` and the per-mask core samples `HCoreM rd (dec x)` are per record.

## The simulator

`wholeProofSim` sees the statement `(cl, fx)` and the public maps `dummy`, `toC`, `dec`, `V`,
`lay`, `rd`; its randomness is a per-mask core sample `HCoreM rd (dec x)` for every record `x`,
the salt table and `B` digests. It reads the challenges `c` of the stream run on `dummy`
(`streamChal`, which is also the challenge prefix of the memoized code on any table,
`streamChal_eq_memo`), lays the per-mask simulated view `assembleM rd (dec x) (V x) (core x)`,
`x = toC cl c`, out as an algebraic part (`lay cl c`), and outputs the bytes and the programmed
log of the memoized code on it.

## The relation

`wholeRel`: the claims, a table covering the fixed tree, and a witness honest at all but a
fraction `εL` of the stage-2 pairs `(β, γ)`, for the circuit of every record whose run has those
`(β, γ)` (LogUp has no honest stage-2 trace where a denominator vanishes).

## The hybrid

* `algGap_mask`, `algGap_maskP`: at a record satisfying `HGoodM` and `FriGood`, with an honest
  witness, the honest view and the per-mask simulated view have the same law
  (`hiding_hvzk_heights_fri_mask`); the gap is otherwise at most `1`.
* `hvzk_of_layHybrid`: the lazily sampled prover and the simulator differ by at most the layout
  hybrid `LayHybridClose … ε` plus the average over salts and answers of the indicator of a bad
  record or a dishonest witness at the stream run's challenges.
* `layHybridClose_of_parts`: the layout hybrid from the freshness of the three stream runs
  (`RealFresh`, `DummyFresh`, `LayoutFresh`), the agreement of fresh runs (`FreshAgree`) and the
  hidden-key bound (`HiddenUnhit`).
* `realFresh_of_shape`, `dummyFresh_of_shape`: the freshness of the real and the dummy stream
  runs at the loss `epsMemo`, from the shape of the algebraic part and the cover of the fixed tree
  by the key's table (`avg_nfP_hidingSingleProveMOWith_total`).
* `avg_badAtP_le`, `wholeBadBound_memo`: the bad records and dishonest witnesses of the stream
  run, from the law of the algebraic sample (`streamAlgLaw_memo`) and of `(β, γ)`
  (`StreamBGLaw`).

The single-circuit obligations `AlgRealizesRunK`, `LayOpensK`, `CompPremisesK`, `LayoutFreshK`,
`FreshAgreeK`, `HiddenUnhitK` and the relation `relK` are the special case of a constant record
circuit; they are the form in which the supporting developments state their lemmas.

## The keyed game

`keyedA1 ms A1`: key generation with its table (`keygenTableOf ms`), then the adversary on the
generated root; the statement is the claims with the table.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.ByteZk (progRun expect_eq_avg_progRun)
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## The statement, the witness and the prover -/

section Defs

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- The statement of the keyed prover: the claims and the node table of the key. -/
abbrev KStmt : Type := ByteZk.Claims × NodeTable

/-- The witness at every pair of stage-2 challenges `(β, γ)`, read in `Fp3Model`. -/
abbrev WitBG (n w P : ℕ) : Type := Fp3Model → Fp3Model → Wit n w P

/-- The witness at the stage-2 challenges of the run challenges `c`. -/
noncomputable def witAt (wt : WitBG n w P) (c : RunChal) : Wit n w P :=
  wt (GoldilocksExt3.toModel c.stark.beta) (GoldilocksExt3.toModel c.stark.gamma)

/-- The bytes of the memoized prover on the statement `s = (cl, fx)`. -/
def codeK (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (alg : HidingAlg) (salts : HidingSalts) :
    OracleComp ByteAns ByteArray :=
  HidingProverKeyed.hidingSingleProveMOWith pk alg salts s.1 fuel s.2

/-- The proof of the memoized prover against the oracle `G`. -/
def proofK (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (fuel : ℕ) (s : KStmt)
    (alg : HidingAlg) (salts : HidingSalts) : Wire.ZkShardProof :=
  (hidingSingleProofMOWith pk alg salts s.1 fuel s.2).run G

/-- **The keyed prover**: the bytes of the memoized prover on the algebraic part `algOf wt r`,
the salt tapes `saltsOf σ` and the table of the statement. -/
def wholeProve (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (nF H L : ℕ) :
    KStmt → WitBG n w P → Rand C WR × SaltRnd nF H L → OracleComp ByteAns ByteArray :=
  fun s wt ρ => codeK pk fuel s (algOf wt ρ.1) (saltsOf ρ.2)

/-- The honest view at the record `toC c`, with the witness at the `(β, γ)` of `c`. -/
noncomputable def viewAt (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β) (wt : WitBG n w P) (c : RunChal)
    (r : Rand C WR) : HView (dec (toC c)) β :=
  realView C (dec (toC c)) (V (toC c)) (witAt wt c).1 (witAt wt c).2 r

/-- **The simulator's challenges are those of its own memoized code**: the stream run of the
memoized code on `dummy`, on any table, reads the challenges `streamChal` of the plain code. -/
theorem streamChal_eq_memo (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg) (s : KStmt)
    (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    runChalOf (logOracle (progRun (hidingSingleProofMOWith pk alg (saltsOf σ) s.1 fuel s.2) []
        (List.ofFn ω)).2) pk alg (saltsOf σ) s.1 fuel =
      streamChal pk fuel alg s.1 σ ω :=
  runChalOf_memo alg (saltsOf σ) pk s.1 fuel s.2 [] (List.ofFn ω)

/-- **The programmed run of the memoized code** outputs the encoding of its proof against the
oracle of its own log. -/
theorem progRun_codeK (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (alg : HidingAlg)
    (salts : HidingSalts) (l : Log ByteAns) (ω : List Digest) :
    progRun (codeK pk fuel s alg salts) l ω =
      (Wire.encodeZkSingle (proofK (logOracle
          (progRun (hidingSingleProofMOWith pk alg salts s.1 fuel s.2) l ω).2) pk fuel s alg salts),
        (progRun (hidingSingleProofMOWith pk alg salts s.1 fuel s.2) l ω).2) := by
  unfold codeK HidingProverKeyed.hidingSingleProveMOWith proofK
  rw [progRun_bind_pure]
  congr 2
  exact progRun_fst_eq_run _ l ω (fun _ => default)

end Defs

/-! ## The named obligations of the layout -/

section Obligations

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- **The algebraic part of the keyed proof is the image of the honest view at the run's
challenges, with the witness at the run's `(β, γ)`.** For every oracle `G`, salt tapes and
randomness `r`, the algebraic part of the memoized proof on `algOf wt r` is
`pub c (viewAt … wt c r)`, `c` the run's challenges. -/
def AlgRealizesRunK (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C WR → HidingAlg) (s : KStmt) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (wt : WitBG n w P) : Prop :=
  ∀ (r : Rand C WR) (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts),
    algPartOf (proofK G pk fuel s (algOf wt r) salts) =
      pub (runChalOf G pk (algOf wt r) salts s.1 fuel)
        (viewAt C toC dec V wt (runChalOf G pk (algOf wt r) salts s.1 fuel) r)

/-- **The layout of a view opens that view** in the memoized proof: if the run on `lay c v` draws
the challenges `c`, the algebraic part of its proof is `pub c v`. -/
def LayOpensK (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (s : KStmt) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) : Prop :=
  ∀ c v (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts),
    runChalOf G pk (lay c v) salts s.1 fuel = c →
      algPartOf (proofK G pk fuel s (lay c v) salts) = pub c v

/-- **The two algebraic parts open claims of the same shape** at every STARK run: the same
matrices, widths and log degrees of the opened values, so the same folding schedule. -/
def ClaimShapeEq (pk : ProvingKey) (a b : HidingAlg) : Prop :=
  ∀ sr : StarkRun, claimShape (claimsOfRun pk.pub sr (a.opened sr.ch)) =
    claimShape (claimsOfRun pk.pub sr (b.opened sr.ch))

/-- **Equal dimensions, the folding rounds under a claim-shape premise.** The stage-1, stage-2
and quotient groups of `a` and `b` have equal dimensions at every challenge; the folding rounds
have equal dimensions at every STARK run at which the opened claims of `a` and `b` have the same
shape (the round matrices are codewords of the schedule the claim shape fixes). -/
def SameDimsK (pk : ProvingKey) (a b : HidingAlg) : Prop :=
  dimsOf a.stage1 = dimsOf b.stage1 ∧
    (∀ x y, dimsOf (a.stage2 x y) = dimsOf (b.stage2 x y)) ∧
    (∀ x y z, dimsOf (a.quotient x y z) = dimsOf (b.quotient x y z)) ∧
    ∀ (sr : StarkRun) sched betas i,
      claimShape (claimsOfRun pk.pub sr (a.opened sr.ch)) =
          claimShape (claimsOfRun pk.pub sr (b.opened sr.ch)) →
        dimsOf [a.friRound sr.ch sched betas i] = dimsOf [b.friRound sr.ch sched betas i]

theorem SameDimsK.refl (pk : ProvingKey) (a : HidingAlg) : SameDimsK pk a a :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem ClaimShapeEq.refl (pk : ProvingKey) (a : HidingAlg) : ClaimShapeEq pk a a :=
  fun _ => rfl
/-- The premises of the layout hybrid at the statement `s` and the witness `wt`: the relation,
the realization of the honest proof by its view, the layout opening its view, claims of the same
shape and equal dimensions. -/
def CompPremisesK (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (s : KStmt) (wt : WitBG n w P) :
    Prop :=
  Rel s wt ∧ AlgRealizesRunK C pk fuel algOf s toC dec V pub wt ∧
    LayOpensK C pk fuel s toC dec lay pub ∧
    (∀ r c v, ClaimShapeEq pk (algOf wt r) (lay c v) ∧ SameDimsK pk (algOf wt r) (lay c v)) ∧
    (∀ c v, ClaimShapeEq pk dummy (lay c v) ∧ SameDimsK pk dummy (lay c v))

end Obligations

/-! ## The runs of the hybrid -/

section Runs

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- The programmed run of the keyed prover. -/
def realRunK (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (s : KStmt) (wt : WitBG n w P)
    (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : ByteArray × Log ByteAns :=
  progRun (wholeProve C pk fuel algOf nF H L s wt (r, σ)) [] (List.ofFn ω)

/-- The layout of the honest view at the challenges of the stream run on `dummy`. -/
noncomputable def layAlgK (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey)
    (fuel : ℕ) (dummy : HidingAlg) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (s : KStmt) (wt : WitBG n w P)
    (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : HidingAlg :=
  lay (streamChal pk fuel dummy s.1 σ ω)
    (viewAt C toC dec V wt (streamChal pk fuel dummy s.1 σ ω) r)

/-- The programmed run of the memoized code on the layout of the honest view. -/
noncomputable def layRunK (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey)
    (fuel : ℕ) (dummy : HidingAlg) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (s : KStmt) (wt : WitBG n w P)
    (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : ByteArray × Log ByteAns :=
  progRun (codeK pk fuel s (layAlgK C pk fuel dummy toC dec V lay s wt r σ ω) (saltsOf σ)) []
    (List.ofFn ω)

end Runs

/-! ## The residual statements -/

section Residual

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- **Freshness of the keyed prover's stream run**: for every statement with a witness, the
programmed keyed prover repeats a query with probability at most `ε`. -/
def RealFresh (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, Rel s wt →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
      DecodeZk.ind (¬ ProgFresh (wholeProve C pk fuel algOf nF H L s wt (r, σω.1)) []
        (List.ofFn σω.2)))) ≤ ε

/-- **Freshness of the stream run on `dummy`** at every statement with a witness. -/
def DummyFresh (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, Rel s wt → avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
    DecodeZk.ind (¬ ProgFresh (codeK pk fuel s dummy (saltsOf σω.1)) [] (List.ofFn σω.2))) ≤ ε

/-- **Freshness of the layout run**: under the premises, the programmed memoized code on the
layout of the honest view repeats a query with probability at most `ε`. -/
def LayoutFreshK (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremisesK Rel C pk fuel algOf dummy toC dec V lay pub s wt →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
      DecodeZk.ind (¬ ProgFresh (codeK pk fuel s
        (layAlgK C pk fuel dummy toC dec V lay s wt r σω.1 σω.2) (saltsOf σω.1)) []
        (List.ofFn σω.2)))) ≤ ε

/-- **Fresh runs agree outside hidden keys** (deterministic). Under the premises, when the
programmed keyed prover, the programmed code on `dummy` and the programmed code on the layout
all have fresh queries, the real and the layout run output the same bytes, and their logs agree
with the middle log `M` outside the keys `H₁`, resp. `H₂`. Expected instance: `M` the real log
without the entries of the unopened salted leaves, `H₁`, `H₂` the keys of the unopened salted
leaves of the two runs. -/
def FreshAgreeK (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) : Prop :=
  ∀ s wt, CompPremisesK Rel C pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ r σ ω, ProgFresh (wholeProve C pk fuel algOf nF H L s wt (r, σ)) [] (List.ofFn ω) →
      ProgFresh (codeK pk fuel s dummy (saltsOf σ)) [] (List.ofFn ω) →
      ProgFresh (codeK pk fuel s (layAlgK C pk fuel dummy toC dec V lay s wt r σ ω)
        (saltsOf σ)) [] (List.ofFn ω) →
      (realRunK C pk fuel algOf s wt r σ ω).1 =
          (layRunK C pk fuel dummy toC dec V lay s wt r σ ω).1 ∧
        (∀ x, ¬ H₁ s wt r σ ω x →
          (realRunK C pk fuel algOf s wt r σ ω).2.dlookup x = (M s wt r σ ω).dlookup x) ∧
        (∀ x, ¬ H₂ s wt r σ ω x →
          (layRunK C pk fuel dummy toC dec V lay s wt r σ ω).2.dlookup x =
            (M s wt r σ ω).dlookup x)

/-- **The hidden keys stay unqueried.** Under the premises, a distinguisher with at most `Q2`
queries, run on the bytes of the layout run from the middle log `M`, ends with a key of `H₁` in
its log, plus the same for `H₂`, with average probability at most `ε`. -/
def HiddenUnhitK (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) (Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremisesK Rel C pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ D : ByteArray → OracleComp ByteAns Bool, (∀ π, (D π).QueryBound Q2) →
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
        prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σω.1 σω.2 x)
            (D (layRunK C pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2) +
          prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σω.1 σω.2 x)
            (D (layRunK C pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2))) ≤ ε

end Residual

/-! ## The algebraic gap with per-mask point sets -/

section Gap

variable {n w S P R WR : ℕ} {Cf : Type}

/-- Good records for the per-mask simulator: `HGoodM` and the FRI conditions. -/
def FriGoodAtM (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (dec : Cf → HChal C WR) (rs : Cf → List (ℕ × Fp3Model))
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (s : Cf → Fin R → Fp3Model)
    (x : Cf) : Prop :=
  HGoodM rd C (dec x) ∧ ByteZk.FriGood C (dec x) (rs x) (Q x) (Pq x) (s x)

/-- **The per-mask algebraic gap**: on a good record with an honest witness the honest and the
per-mask simulated views have the same law (`hiding_hvzk_heights_fri_mask`); otherwise both tests
lie in `[0, 1]`. -/
theorem algGap_mask (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (hC : HShapeOk C)
    (hR : 0 < R) (rd : Fin n → Fin P → Prop) [DecidableRel rd] (hread : ReadsOnly C rd)
    (dec : Cf → HChal C WR) (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model)
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (s : Cf → Fin R → Fp3Model)
    {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β) (x : Cf) (wt : Wit n w P)
    (T : HView (dec x) β → ℝ) (hT0 : ∀ v, 0 ≤ T v) (hT1 : ∀ v, T v ≤ 1) :
    |avg (fun r : Rand C WR => T (realView C (dec x) (friV rs cw Q Pq s er x) wt.1 wt.2 r)) -
      avg (fun core : HCoreM rd (dec x) =>
        T (assembleM rd (dec x) (friV rs cw Q Pq s er x) core))| ≤
      DecodeZk.ind (¬ (FriGoodAtM C rd dec rs Q Pq s x ∧ HHonest C wt.1 wt.2)) := by
  by_cases hg : FriGoodAtM C rd dec rs Q Pq s x ∧ HHonest C wt.1 wt.2
  · obtain ⟨⟨hG, hF⟩, hw⟩ := hg
    have hmass := fun y => hiding_hvzk_heights_fri_mask (rd := rd) hC hG hw hread hF.hlen hR
      hF.hrs hF.hA (cw x) (Q x) (Pq x) hF.hQP hF.hxQ hF.hβ hF.hinj hF.hdisj hF.hD hF.hEdeg (s x)
      hF.hPt hF.hnW y
    have heq := Zk.Hiding.avg_comp_eq_of_unifMass hmass
      (fun v => T (v.1, v.2.1, er x v.2.2))
    have e : avg (fun r : Rand C WR => T (realView C (dec x) (friV rs cw Q Pq s er x) wt.1 wt.2 r))
        = avg (fun core : HCoreM rd (dec x) =>
          T (assembleM rd (dec x) (friV rs cw Q Pq s er x) core)) :=
      heq
    rw [e, sub_self, abs_zero]
    exact DecodeZk.ind_nonneg _
  · have h1 : DecodeZk.ind (¬ (FriGoodAtM C rd dec rs Q Pq s x ∧ HHonest C wt.1 wt.2)) = 1 := by
      unfold DecodeZk.ind
      simp [hg]
    rw [h1, abs_le]
    have a0 := le_avg_of_le (R := Rand C WR)
      (fun r => hT0 (realView C (dec x) (friV rs cw Q Pq s er x) wt.1 wt.2 r))
    have a1 := avg_le_of_le (R := Rand C WR)
      (fun r => hT1 (realView C (dec x) (friV rs cw Q Pq s er x) wt.1 wt.2 r))
    have b0 := le_avg_of_le (R := HCoreM rd (dec x))
      (fun core => hT0 (assembleM rd (dec x) (friV rs cw Q Pq s er x) core))
    have b1 := avg_le_of_le (R := HCoreM rd (dec x))
      (fun core => hT1 (assembleM rd (dec x) (friV rs cw Q Pq s er x) core))
    constructor <;> linarith

end Gap

/-! ## Freshness of the real and the dummy stream runs -/

section Fresh

variable {n w S P R WR nF H L B : ℕ}

/-- **The shape conditions of counted freshness** for an algebraic part: the tree conditions of
its STARK and folding commitments, the shape of its claims at every STARK run, the heights of its
input batches and folding rounds. -/
structure MemoShape (pk : ProvingKey) (alg : HidingAlg) (H L h LS NN hF LSF NNF nR TS : ℕ) :
    Prop where
  stark : StarkTreesOk alg H L h LS NN
  fri : FriTreesOk alg H L hF LSF NNF
  shape : ∀ st : StarkRun, friRounds pk alg st ≤ nR ∧
    tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) +
      tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
        (claimShape (friClaims pk alg st))) ≤ TS
  sh : ∀ st : StarkRun,
    2 ≤ tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) ∧
      (claimValues (friClaims pk alg st)).toList ≠ []
  inputs : InputHeightsOk pk alg
  rounds : RoundHeightsOk pk alg

/-- The freshness loss of the memoized code from the empty log. -/
noncomputable def epsMemo (q fuel h LS NN hF LSF NNF nR TS : ℕ) : ℝ :=
  epsStark 0 h LS NN + epsFri 0 h LSF NNF hF nR TS fuel q

/-- **Counted freshness of the memoized code from the empty log**, averaged over the salts, for a
table that covers the fixed tree. -/
theorem avg_nfP_codeK_le (pk : ProvingKey) (alg : HidingAlg) (s : KStmt) (fuel : ℕ)
    {h LS NN hF LSF NNF nR TS : ℕ} (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L)
    (hs : MemoShape pk alg H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hfx : Cover (saltedMats pk.fixed pk.fixedSalt) s.2) :
    avg (fun σ : SaltRnd nF H L => nfP (codeK pk fuel s alg (saltsOf σ)) []) ≤
      epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS :=
  avg_nfP_hidingSingleProveMOWith_total pk alg s.1 fuel s.2 []
    (starkPhaseFresh_total pk alg s.1 [] hH hL hs.stark noTranscript_nil)
    (friPhaseFresh_total pk alg s.1 fuel hfuel [] hH hL hs.stark hs.fri hnR hs.shape hs.sh
      noTranscript_nil) hs.inputs hs.rounds hfx

/-- The stream probability of a repeated query is the counted lazily sampled one. -/
theorem avg_not_progFresh_eq_nfP {α : Type} (c : OracleComp ByteAns α) {N : ℕ}
    (hc : c.QueryBound N) (hNB : N ≤ B) :
    avg (fun ω : Fin B → Digest => DecodeZk.ind (¬ ProgFresh c [] (List.ofFn ω))) = nfP c [] :=
  avg_not_progFresh_eq_count c hc hNB []

/-- **`RealFresh` from the shape of the algebraic parts**, for a relation whose statements carry
a table covering the fixed tree. -/
theorem realFresh_of_shape (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) {N h LS NN hF LSF NNF nR TS : ℕ}
    (hq : ∀ st wt ρ, (wholeProve C pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L)
    (hs : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2) :
    RealFresh Rel C pk fuel algOf nF H L B
      (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS) := by
  intro st wt hR
  refine (avg_swap3 (fun (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) =>
    DecodeZk.ind (¬ ProgFresh (wholeProve C pk fuel algOf nF H L st wt (r, σ)) []
      (List.ofFn ω)))).symm.trans_le ?_
  rw [avg_prod]
  refine (avg_mono fun r => ?_).trans (le_of_eq (avg_const _))
  refine le_of_eq_of_le (congrArg avg (funext fun σ => avg_not_progFresh_eq_nfP _
    (hq st wt (r, σ)) hNB)) ?_
  exact avg_nfP_codeK_le pk (algOf wt r) st fuel hfuel hH hL (hs wt r) hnR (hcov st wt hR)

/-- **`DummyFresh` from the shape of the dummy.** -/
theorem dummyFresh_of_shape (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) {N h LS NN hF LSF NNF nR TS : ℕ}
    (hq : ∀ st (σ : SaltRnd nF H L), (codeK pk fuel st dummy (saltsOf σ)).QueryBound N)
    (hNB : N ≤ B) (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L)
    (hs : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2) :
    DummyFresh Rel pk fuel dummy nF H L B
      (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS) := by
  intro st wt hR
  have e : ∀ σ : SaltRnd nF H L, avg (fun ω : Fin B → Digest =>
      DecodeZk.ind (¬ ProgFresh (codeK pk fuel st dummy (saltsOf σ)) [] (List.ofFn ω))) =
      nfP (codeK pk fuel st dummy (saltsOf σ)) [] := fun σ =>
    avg_not_progFresh_eq_nfP _ (hq st σ) hNB
  calc avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        DecodeZk.ind (¬ ProgFresh (codeK pk fuel st dummy (saltsOf σω.1)) []
          (List.ofFn σω.2)))
      = avg (fun σ : SaltRnd nF H L => avg (fun ω : Fin B → Digest =>
          DecodeZk.ind (¬ ProgFresh (codeK pk fuel st dummy (saltsOf σ)) []
            (List.ofFn ω)))) := avg_prod _
    _ = avg (fun σ : SaltRnd nF H L => nfP (codeK pk fuel st dummy (saltsOf σ)) []) :=
        congrArg avg (funext e)
    _ ≤ _ := avg_nfP_codeK_le pk dummy st fuel hfuel hH hL hs hnR (hcov st wt hR)

end Fresh

/-! ## The relation and the stage-2 challenges -/

section Rel

variable {n w S P R WR nF H L B : ℕ}

/-- **The relation of the keyed prover**: the witness publishes the claims, the statement's table
covers the fixed tree, and the witness is honest at all but a fraction `εL` of the stage-2
challenge pairs. -/
def relK (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : WitBG n w P → ByteZk.Claims) (pk : ProvingKey) (εL : ℝ) :
    KStmt → WitBG n w P → Prop :=
  fun s wt => claimsOf wt = s.1 ∧ Cover (saltedMats pk.fixed pk.fixedSalt) s.2 ∧
    avg (fun bg : Fp3Model × Fp3Model =>
      DecodeZk.ind (¬ HHonest C (wt bg.1 bg.2).1 (wt bg.1 bg.2).2)) ≤ εL

/-- **The law of the stage-2 challenges of the stream run on `dummy`**: for every claims and every
test with values in `[0, 1]`, the expectation at `(β, γ)` of the stream run is at most its uniform
average plus `δ`. -/
def StreamBGLaw (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) (nF H L B : ℕ) (δ : ℝ) :
    Prop :=
  ∀ (cl : ByteZk.Claims) (f : Fp3Model × Fp3Model → ℝ), (∀ a, 0 ≤ f a) → (∀ a, f a ≤ 1) →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
      f (GoldilocksExt3.toModel (streamChal pk fuel dummy cl σω.1 σω.2).stark.beta,
        GoldilocksExt3.toModel (streamChal pk fuel dummy cl σω.1 σω.2).stark.gamma)) ≤
      avg f + δ

end Rel

/-! ## The bad-record bound of the per-mask records -/

section Bad

variable {nF H L B : ℕ} {Cf : Type}

/-- The law error of the memoized prover's stream challenges (`streamAlgLaw_memo`). -/
noncomputable def lawLoss (fuel kOpen Mz MS MP C1 : ℕ) : ℝ :=
  deltaZ Mz + (deltaS kOpen MS C1 + deltaP fuel MP + epsP kOpen MS C1) + epsD Mz +
    (epsD Mz + epsD (Mz + extQ) + epsD Mz)

/-- **The bad-record bound from the shape of the dummy.** Every good-record predicate `Good` that
holds at each record whose algebraic sample is neither `AlgBad` nor `BetaBad` (for the per-mask
records `FriGoodAt C₀ NumOf rdAdj …` this is `ByteZk.heightsFriGoodM_of_not_bad` under
`ShippedShapeM`) fails at the stream run's record with probability at most
`algBad kOpen + 2 / p³ + lawLoss …`, under the query counts and claim shapes of the plain code on
`dummy` (`streamAlgLaw_memo`). -/
theorem wholeBadBound_memo {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Good : Cf → Prop)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) → Good x)
    (Mz MS MP C1 Qc : ℕ) (hfuel : fuel < Goldilocks.order)
    (htoAlg : ∀ cl c, toAlg (toC cl c) = algSampleRC kOpen c) {N : ℕ}
    (hQ : ∀ (cl : ByteZk.Claims) (σ : SaltRnd nF H L),
      (hidingSingleProofO pk dummy (saltsOf σ) cl fuel).QueryBound N) (hNB : N ≤ B)
    (hM : ∀ salts cl, (preZO pk dummy salts cl).QueryBound Mz) (hMS : Mz + extQ ≤ MS)
    (hMP : MS + (C1 + kOpen) * extQ + Qc ≤ MP)
    (hshape : ∀ x z, 2 ≤ Fri.tensorNumChallenges (mwOf pk dummy x z) ∧
      Fri.tensorNumChallenges (mwOf pk dummy x z) ≤ C1 ∧
      Fri.tensorNumChallenges (moOf pk dummy x z) = kOpen ∧
      (Fri.claimValues (clOf pk dummy x z)).toList ≠ [])
    (hround : ∀ x z,
      1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk dummy x z))).length)
    (hQc : ∀ (salts : HidingSalts) x z (t : Fri.TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
        [dummy.friRound (mkSR dummy x z).ch t #[] 0] (salts.fri 0)).QueryBound Qc) :
    WholeBadBound pk fuel dummy toC Good nF H L B
      (ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
        lawLoss fuel kOpen Mz MS MP C1) := by
  refine wholeBadBound_of_law oR pk fuel dummy toC toAlg Good hgood fun cl₀ cl f hf0 hf1 => ?_
  have h := streamAlgLaw_memo pk dummy fuel kOpen Mz MS MP C1 Qc hfuel (toC cl₀) toAlg
    (htoAlg cl₀) hQ hNB hM hMS hMP hshape hround hQc cl f hf0 hf1
  simp only [streamChalMO_eq] at h
  exact h

end Bad

/-! ## The keyed game -/

section Game

variable {n w P : ℕ}

/-- **The first phase of the keyed game**: key generation keeping the node table of the fixed
tree over `ms`, then the adversary on the generated root; the statement is the adversary's
claims with the table. -/
def keyedA1 (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St)) :
    OracleComp ByteAns (KStmt × WitBG n w P × St) :=
  (HidingProverKeyed.keygenTableOf ms).bind fun dt =>
    (A1 dt.1).bind fun z => .pure ((z.1, dt.2), z.2.1, z.2.2)

/-- Key generation makes at most `treeQ hfix` queries, `hfix` a bound on the fixed tree's height. -/
theorem qb_keygenTableOf (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {hfix : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) :
    (HidingProverKeyed.keygenTableOf ms).QueryBound (treeQ hfix) :=
  (qb_nodeFromTO .v6ZkBatch saltedEntriesBytes ms _ 0 0).mono (nodeQ_le_treeQ hh)

/-- The keyed first phase makes at most `treeQ hfix + Q1` queries. -/
theorem qb_keyedA1 (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St)) {hfix Q1 : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) (hA1 : ∀ d, (A1 d).QueryBound Q1) :
    (keyedA1 ms A1).QueryBound (treeQ hfix + Q1) :=
  (qb_keygenTableOf ms hh).bind fun dt =>
    ((hA1 dt.1).bind fun _ => queryBound_pure _ 0).mono (by omega)

end Game

/-! ## The theorem -/
/-! ## The closed-form loss -/

section Loss

theorem epsStark_nonneg (m h LS NN : ℕ) : 0 ≤ epsStark m h LS NN := by
  unfold epsStark
  have h1 : (0 : ℝ) ≤ 3 * ((LS : ℝ) * (((m + (3 * treeQ h + 4 * extQ) : ℕ) : ℝ) /
      Fintype.card Wire.Salt) + (NN : ℝ) * (((m + (3 * treeQ h + 4 * extQ) : ℕ) : ℝ) /
      Fintype.card Digest)) := by positivity
  have := qBnd_nonneg (2 * extQ) (m + treeQ h)
  have := qBnd_nonneg extQ (m + (2 * treeQ h + 2 * extQ))
  have := qBnd_nonneg extQ (m + (3 * treeQ h + 3 * extQ))
  have := epsD_nonneg (m + treeQ h)
  have := epsD_nonneg (m + treeQ h + extQ)
  have := epsD_nonneg (m + (2 * treeQ h + 2 * extQ))
  linarith

theorem epsFri_nonneg (m h LSF NNF hF nR TS fuel q : ℕ) :
    0 ≤ epsFri m h LSF NNF hF nR TS fuel q := by
  have kS : ∀ a b : ℕ, (0 : ℝ) ≤ (a : ℝ) * ((b : ℝ) / Fintype.card Wire.Salt) := fun a b => by
    positivity
  have kD : ∀ a b : ℕ, (0 : ℝ) ≤ (a : ℝ) * ((b : ℝ) / Fintype.card Digest) := fun a b => by
    positivity
  unfold epsFri betaS
  generalize friM m h hF TS nR fuel = F
  have := epsD_nonneg (m + treeQ h)
  have := epsD_nonneg (m + treeQ h + extQ)
  have := epsD_nonneg (m + (2 * treeQ h + 2 * extQ))
  have := epsD_nonneg (m + (3 * treeQ h + 3 * extQ))
  have := qBnd_nonneg (TS * extQ) (m + (3 * treeQ h + 4 * extQ))
  have := schedEx_nonneg TS (m + (3 * treeQ h + 4 * extQ))
  have := qBnd_nonneg (8 * fuel + 8) F
  have := qBnd_nonneg extQ F
  have := epsX_nonneg F
  have := qBnd_nonneg (8 * q) (F + (8 * fuel + 8))
  have := kS LSF F
  have := kD NNF F
  have h1 : (0 : ℝ) ≤ (nR : ℝ) * ((LSF : ℝ) * ((F : ℝ) / Fintype.card Wire.Salt) +
        (NNF : ℝ) * ((F : ℝ) / Fintype.card Digest) +
        ((qBnd (8 * fuel + 8) F + qBnd (8 * fuel + 8) F) +
          (qBnd extQ F + (qBnd extQ F + epsX F)))) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  linarith

theorem epsMemo_nonneg (q fuel h LS NN hF LSF NNF nR TS : ℕ) :
    0 ≤ epsMemo q fuel h LS NN hF LSF NNF nR TS :=
  add_nonneg (epsStark_nonneg _ _ _ _) (epsFri_nonneg _ _ _ _ _ _ _ _ _)

theorem lawLoss_nonneg (fuel kOpen Mz MS MP C1 : ℕ) : 0 ≤ lawLoss fuel kOpen Mz MS MP C1 := by
  unfold lawLoss
  have := deltaZ_nonneg Mz
  have := deltaS_nonneg kOpen MS C1
  have := deltaP_nonneg fuel MP
  have := epsP_nonneg kOpen MS C1
  have := epsD_nonneg Mz
  have := epsD_nonneg (Mz + extQ)
  linarith

/-- The unpredictability term of one side: a fixed query is one of the `LS` salted inputs with
a uniform salt, or one of the `NN + nT + 1` inputs that start with an answer digest or the
stage-1 commitment. -/
noncomputable def unpredLossK (LS NN nT : ℕ) : ℝ :=
  (LS : ℝ) / Fintype.card Wire.Salt + ((NN : ℝ) + nT + 1) / 2 ^ 256

theorem unpredLossK_nonneg (LS NN nT : ℕ) : 0 ≤ unpredLossK LS NN nT := by
  unfold unpredLossK; positivity

end Loss

/-! ## The circuit of a record -/

section Circ

variable {n w S P R : ℕ} {Cf : Type}

/-- The numerators of the circuits, as `HCircuit.Num`. -/
abbrev NumFam (n w P : ℕ) : Type :=
  Fin n → (Fin P → Fp3Model) → MvPolynomial ((Fin w ⊕ Fin w) ⊕ (Fin P × Fin 3)) Fp3Model[X]

/-- **The circuit of the record `x`**: the shape of `C₀` with the numerators `NumOf x`. -/
def circOf (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)
    (x : Cf) : HCircuit GoldilocksField Fp3Model 3 n w S P R :=
  { C₀ with Num := NumOf x }

/-- The shape conditions do not read the numerators. -/
theorem hShapeOk_circOf {C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R} (hC : HShapeOk C₀)
    (NumOf : Cf → NumFam n w P) (x : Cf) : HShapeOk (circOf C₀ NumOf x) :=
  ⟨hC.prime, hC.denMonic, hC.S_pos, hC.N_pos, hC.g_ne, hC.g_pow, hC.g_N⟩

end Circ

/-! ## The simulator, the runs and the named obligations -/

section PerRecord

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}
variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- The honest view at the record `toC cl c`, for the circuit of that record and the witness at
the `(β, γ)` of `c`. -/
noncomputable def viewAtP (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β) (cl : ByteZk.Claims)
    (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR) : HView (dec (toC cl c)) β :=
  realView (circOf C₀ NumOf (toC cl c)) (dec (toC cl c)) (V (toC cl c)) (witAt wt c).1
    (witAt wt c).2 r

/-- **The simulator.** From the statement `s = (cl, fx)`, a per-mask core sample for every
record, the salt table and `B` digests: read the challenges `c` of the stream run on `dummy`,
lay the per-mask simulated view at the record `toC cl c` out as an algebraic part, output the
bytes and the programmed log of the memoized code on it. -/
noncomputable def wholeProofSim (rd : Fin n → Fin P → Prop) [DecidableRel rd] (pk : ProvingKey)
    (fuel : ℕ) (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (nF H L B : ℕ) :
    KStmt → ((∀ x : Cf, HCoreM rd (dec x)) × SaltRnd nF H L × (Fin B → Digest)) →
      ByteArray × Log ByteAns :=
  fun s ρ =>
    let c := streamChal pk fuel dummy s.1 ρ.2.1 ρ.2.2
    progRun (codeK pk fuel s (lay s.1 c (assembleM rd (dec (toC s.1 c)) (V (toC s.1 c))
      (ρ.1 (toC s.1 c)))) (saltsOf ρ.2.1)) [] (List.ofFn ρ.2.2)

/-- **The algebraic part of the proof is the image of the honest view at the run's
challenges.** For every oracle `G`, salt tapes and randomness `r`, the algebraic part of the
memoized proof on `algOf wt r` is `pub cl c (viewAtP … cl wt c r)`, `c` the run's challenges and
the witness at the run's `(β, γ)`. -/
def AlgRealizesRun (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (s : KStmt) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (wt : WitBG n w P) : Prop :=
  ∀ (r : Rand C₀ WR) (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts),
    algPartOf (proofK G pk fuel s (algOf wt r) salts) =
      pub s.1 (runChalOf G pk (algOf wt r) salts s.1 fuel)
        (viewAtP C₀ NumOf toC dec V s.1 wt (runChalOf G pk (algOf wt r) salts s.1 fuel) r)

/-- **The layout of a view opens that view**: if the run on `lay cl c v` draws the challenges
`c`, the algebraic part of its proof is `pub cl c v`. -/
def LayOpens (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart) : Prop :=
  ∀ c v (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts),
    runChalOf G pk (lay s.1 c v) salts s.1 fuel = c →
      algPartOf (proofK G pk fuel s (lay s.1 c v) salts) = pub s.1 c v

/-- The premises of the layout hybrid at the statement `s` and the witness `wt`: the relation,
the realization of the honest proof by its view, the layout opening its view, claims of the same
shape and equal dimensions. -/
def CompPremises (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (s : KStmt) (wt : WitBG n w P) : Prop :=
  Rel s wt ∧ AlgRealizesRun C₀ NumOf pk fuel algOf s toC dec V pub wt ∧
    LayOpens C₀ NumOf pk fuel s toC dec lay pub ∧
    (∀ r c v, ClaimShapeEq pk (algOf wt r) (lay s.1 c v) ∧
      SameDimsK pk (algOf wt r) (lay s.1 c v)) ∧
    (∀ c v, ClaimShapeEq pk dummy (lay s.1 c v) ∧ SameDimsK pk dummy (lay s.1 c v))

/-- The programmed run of the whole prover. -/
def realRun (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (s : KStmt) (wt : WitBG n w P) (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    ByteArray × Log ByteAns :=
  progRun (codeK pk fuel s (algOf wt r) (saltsOf σ)) [] (List.ofFn ω)

/-- The layout of the honest view at the challenges of the stream run on `dummy`. -/
noncomputable def layAlg (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (s : KStmt) (wt : WitBG n w P) (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    HidingAlg :=
  lay s.1 (streamChal pk fuel dummy s.1 σ ω)
    (viewAtP C₀ NumOf toC dec V s.1 wt (streamChal pk fuel dummy s.1 σ ω) r)

/-- The programmed run of the memoized code on the layout of the honest view. -/
noncomputable def layRun (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (s : KStmt) (wt : WitBG n w P) (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    ByteArray × Log ByteAns :=
  progRun (codeK pk fuel s (layAlg C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω)
    (saltsOf σ)) [] (List.ofFn ω)

/-- **The layout hybrid.** Under the premises, every distinguisher with at most `Q2` queries
separates the programmed whole prover from the programmed memoized code on the layout of the
honest view (both averaged over salts, answers and algebraic randomness) by at most `ε`. -/
def LayHybridClose (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (nF H L B Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ D : ByteArray → OracleComp ByteAns Bool, (∀ π, (D π).QueryBound Q2) →
      |avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
          expect accept (D (realRun C₀ pk fuel algOf s wt r σω.1 σω.2).1)
            (realRun C₀ pk fuel algOf s wt r σω.1 σω.2).2)) -
        avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
          expect accept (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).2))| ≤ ε

/-- **Freshness of the layout run**: under the premises, the programmed memoized code on the
layout of the honest view repeats a query with probability at most `ε`. -/
def LayoutFresh (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
      DecodeZk.ind (¬ ProgFresh (codeK pk fuel s
        (layAlg C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2) (saltsOf σω.1)) []
        (List.ofFn σω.2)))) ≤ ε

/-- **Fresh runs agree outside hidden keys** (deterministic). Under the premises, when the
programmed whole prover, the programmed code on `dummy` and the programmed code on the layout
all have fresh queries, the real and the layout run output the same bytes, and their logs agree
with the middle log `M` outside the keys `H₁`, resp. `H₂`. Expected instance: `M` the real log
without the entries of the unopened salted leaves, `H₁`, `H₂` the keys of the unopened salted
leaves of the two runs. -/
def FreshAgree (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) : Prop :=
  ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ r σ ω, ProgFresh (codeK pk fuel s (algOf wt r) (saltsOf σ)) [] (List.ofFn ω) →
      ProgFresh (codeK pk fuel s dummy (saltsOf σ)) [] (List.ofFn ω) →
      ProgFresh (codeK pk fuel s (layAlg C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω)
        (saltsOf σ)) [] (List.ofFn ω) →
      (realRun C₀ pk fuel algOf s wt r σ ω).1 =
          (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1 ∧
        (∀ x, ¬ H₁ s wt r σ ω x →
          (realRun C₀ pk fuel algOf s wt r σ ω).2.dlookup x = (M s wt r σ ω).dlookup x) ∧
        (∀ x, ¬ H₂ s wt r σ ω x →
          (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).2.dlookup x =
            (M s wt r σ ω).dlookup x)

/-- **The hidden keys stay unqueried.** Under the premises, a distinguisher with at most `Q2`
queries, run on the bytes of the layout run from the middle log `M`, ends with a key of `H₁` in
its log, plus the same for `H₂`, with average probability at most `ε`. -/
def HiddenUnhit (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) (Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ D : ByteArray → OracleComp ByteAns Bool, (∀ π, (D π).QueryBound Q2) →
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σω.1 σω.2 x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2) +
          prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σω.1 σω.2 x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2))) ≤ ε

/-- **The relation**: the witness publishes the claims, the statement's table covers the fixed
tree, and the witness is honest at all but a fraction `εL` of the pairs `(β, γ)`, for the circuit
of every record `toC cl c` with `c` at those `(β, γ)`. -/
def wholeRel (claimsOf : WitBG n w P → ByteZk.Claims) (pk : ProvingKey)
    (toC : ByteZk.Claims → RunChal → Cf) (εL : ℝ) : KStmt → WitBG n w P → Prop :=
  fun s wt => claimsOf wt = s.1 ∧ Cover (saltedMats pk.fixed pk.fixedSalt) s.2 ∧
    avg (fun bg : Fp3Model × Fp3Model => DecodeZk.ind (¬ ∀ c : RunChal,
      (GoldilocksExt3.toModel c.stark.beta, GoldilocksExt3.toModel c.stark.gamma) = bg →
        HHonest (circOf C₀ NumOf (toC s.1 c)) (wt bg.1 bg.2).1 (wt bg.1 bg.2).2)) ≤ εL

end PerRecord

/-! ## The algebraic gap at a record and the composition -/

section Compose

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]
variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- Good records: `HGoodM` and the FRI conditions, for the circuit of the record. -/
def FriGoodAt (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model)
    (x : Cf) : Prop :=
  HGoodM rd (circOf C₀ NumOf x) (dec x) ∧
    ByteZk.FriGood (circOf C₀ NumOf x) (dec x) (rs x) (Q x) (Pq x) (sc x)

/-- The indicator of a bad record or a dishonest witness at the claims `cl` and the
challenges `c`. -/
noncomputable def badAtP (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) (wt : WitBG n w P)
    (cl : ByteZk.Claims) (c : RunChal) : ℝ :=
  DecodeZk.ind (¬ (FriGoodAt C₀ NumOf rd dec rs Q Pq sc (toC cl c) ∧
    HHonest (circOf C₀ NumOf (toC cl c)) (witAt wt c).1 (witAt wt c).2))

omit [Fintype Cf] [DecidableEq Cf] in
/-- **The per-mask algebraic gap at a record**, for the circuit of the record. -/
theorem algGap_maskP (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (sc : Cf → Fin R → Fp3Model) {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (x : Cf) (wt : Wit n w P) (T : HView (dec x) β → ℝ) (hT0 : ∀ v, 0 ≤ T v)
    (hT1 : ∀ v, T v ≤ 1) :
    |avg (fun r : Rand C₀ WR =>
        T (realView (circOf C₀ NumOf x) (dec x) (friV rs cw Q Pq sc er x) wt.1 wt.2 r)) -
      avg (fun core : HCoreM rd (dec x) =>
        T (assembleM rd (dec x) (friV rs cw Q Pq sc er x) core))| ≤
      DecodeZk.ind (¬ (FriGoodAt C₀ NumOf rd dec rs Q Pq sc x ∧
        HHonest (circOf C₀ NumOf x) wt.1 wt.2)) :=
  algGap_mask (circOf C₀ NumOf x) (hShapeOk_circOf hC NumOf x) hR rd (hread x)
    (Cf := Unit) (fun _ => dec x) (fun _ => rs x) (fun _ => cw x) (fun _ => Q x)
    (fun _ => Pq x) (fun _ => sc x) (fun _ => er x) () wt T hT0 hT1

/-- **The whole prover against the simulator, from the layout hybrid.** If the whole prover
makes at most `N ≤ B` queries, then under the premises every distinguisher with at most `Q2`
queries separates the lazily sampled prover from `wholeProofSim` by at most the layout hybrid's
`ε` plus the average, over salts and answers, of `badAtP` at the challenges of the stream run on
`dummy`: the lazily sampled prover is its programmed run on `B` uniform answers
(`expect_eq_avg_progRun`); the layout run of the honest view and the simulator differ, at fixed
salts and answers, only in the law of the view at the record `toC cl c` (`algGap_maskP`). -/
theorem hvzk_of_layHybrid (Rel : KStmt → WitBG n w P → Prop) (hC : HShapeOk C₀) (hR : 0 < R)
    (rd : Fin n → Fin P → Prop) [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {N Q2 : ℕ} {ε : ℝ}
    (hq : ∀ st wt ρ, (wholeProve C₀ pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hhyb : LayHybridClose C₀ NumOf Rel pk fuel algOf dummy toC dec (friV rs cw Q Pq sc er)
      lay pub nF H L B Q2 ε)
    (st : KStmt) (wt : WitBG n w P)
    (hprem : CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec (friV rs cw Q Pq sc er) lay
      pub st wt)
    (D : ByteArray → OracleComp ByteAns Bool) (hD : ∀ π, (D π).QueryBound Q2) :
    |avg (fun ρ : Rand C₀ WR × SaltRnd nF H L => expect (fun π P => expect accept (D π) P)
        (wholeProve C₀ pk fuel algOf nF H L st wt ρ) []) -
      avg (fun ρ' => expect accept
        (D (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B
          st ρ').1)
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B
          st ρ').2)| ≤
      ε + avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        badAtP C₀ NumOf rd toC dec rs Q Pq sc wt st.1
          (streamChal pk fuel dummy st.1 σω.1 σω.2)) := by
  set V := friV rs cw Q Pq sc er with hV
  let T : (σω : SaltRnd nF H L × (Fin B → Digest)) →
      HView (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) β → ℝ := fun σω v =>
    expect accept (D (progRun (codeK pk fuel st
        (lay st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2) v) (saltsOf σω.1)) []
        (List.ofFn σω.2)).1)
      (progRun (codeK pk fuel st (lay st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2) v)
        (saltsOf σω.1)) [] (List.ofFn σω.2)).2
  have hT0 : ∀ σω v, 0 ≤ T σω v := fun _ _ => expect_nonneg_of accept_nonneg _ _
  have hT1 : ∀ σω v, T σω v ≤ 1 := fun _ _ => expect_le_one_of accept_le_one _ _
  have hreal : avg (fun ρ : Rand C₀ WR × SaltRnd nF H L =>
      expect (fun π P => expect accept (D π) P) (wholeProve C₀ pk fuel algOf nF H L st wt ρ)
        []) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        expect accept (D (realRun C₀ pk fuel algOf st wt r σω.1 σω.2).1)
          (realRun C₀ pk fuel algOf st wt r σω.1 σω.2).2)) := by
    have e : ∀ ρ : Rand C₀ WR × SaltRnd nF H L,
        expect (fun π P => expect accept (D π) P) (wholeProve C₀ pk fuel algOf nF H L st wt ρ)
          [] = avg (fun ω : Fin B → Digest =>
            expect accept (D (realRun C₀ pk fuel algOf st wt ρ.1 ρ.2 ω).1)
              (realRun C₀ pk fuel algOf st wt ρ.1 ρ.2 ω).2) := fun ρ =>
      expect_eq_avg_progRun (fun π P => expect accept (D π) P) _ N B (hq st wt ρ) hNB []
    refine (congrArg avg (funext e)).trans ?_
    exact avg_swap3 (fun r σ ω => expect accept (D (realRun C₀ pk fuel algOf st wt r σ ω).1)
      (realRun C₀ pk fuel algOf st wt r σ ω).2)
  have hsim : avg (fun ρ' : (∀ x : Cf, HCoreM rd (dec x)) × SaltRnd nF H L × (Fin B → Digest) =>
      expect accept (D (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B st
        ρ').1)
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B st ρ').2) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        avg (fun core : HCoreM rd (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) =>
          T σω (assembleM rd (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2)))
            (V (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) core))) := by
    refine (avg_prod _).trans ((avg_comm _).trans (congrArg avg (funext fun σω => ?_)))
    exact avg_pi_eval (F := fun x => HCoreM rd (dec x))
      (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))
      (fun core => T σω (assembleM rd (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2)))
        (V (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) core))
  have hlayT : avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
      expect accept (D (layRun C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2).1)
        (layRun C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2).2)) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        T σω (viewAtP C₀ NumOf toC dec V st.1 wt (streamChal pk fuel dummy st.1 σω.1 σω.2)
          r))) :=
    rfl
  have hgap : |avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
      T σω (viewAtP C₀ NumOf toC dec V st.1 wt (streamChal pk fuel dummy st.1 σω.1 σω.2) r))) -
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        avg (fun core : HCoreM rd (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) =>
          T σω (assembleM rd (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2)))
            (V (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) core)))| ≤
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        badAtP C₀ NumOf rd toC dec rs Q Pq sc wt st.1
          (streamChal pk fuel dummy st.1 σω.1 σω.2)) :=
    (abs_avg_sub_le_avg _ _).trans (avg_mono fun σω =>
      algGap_maskP C₀ NumOf hC hR rd hread dec rs cw Q Pq sc er
        (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))
        (witAt wt (streamChal pk fuel dummy st.1 σω.1 σω.2)) (T σω) (hT0 σω) (hT1 σω))
  have hh := hhyb st wt hprem D hD
  rw [hlayT] at hh
  rw [hreal, hsim]
  exact (abs_sub_le _ _ _).trans (add_le_add hh hgap)

omit [Fintype Cf] [DecidableEq Cf] in
/-- **The layout hybrid from freshness, agreement and hidden keys.** -/
theorem layHybridClose_of_parts (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    {β : Type} (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) {Q2 : ℕ} {εr εd εl εh : ℝ}
    (hfr : RealFresh Rel C₀ pk fuel algOf nF H L B εr)
    (hfd : DummyFresh Rel pk fuel dummy nF H L B εd)
    (hfl : LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B εl)
    (hag : FreshAgree C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub M H₁ H₂)
    (hhid : HiddenUnhit C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub M H₁ H₂ Q2 εh) :
    LayHybridClose C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B Q2
      (εr + εd + εl + εh) := by
  intro st wt hprem D hD
  have key := abs_avg_accept_sub_le₂ D
    (fun (σω : SaltRnd nF H L × (Fin B → Digest)) (r : Rand C₀ WR) =>
      realRun C₀ pk fuel algOf st wt r σω.1 σω.2)
    (fun σω r => layRun C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2)
    (fun σω r => M st wt r σω.1 σω.2) (fun σω r => H₁ st wt r σω.1 σω.2)
    (fun σω r => H₂ st wt r σω.1 σω.2)
    (fun σω r =>
      ProgFresh (wholeProve C₀ pk fuel algOf nF H L st wt (r, σω.1)) [] (List.ofFn σω.2) ∧
      ProgFresh (codeK pk fuel st dummy (saltsOf σω.1)) [] (List.ofFn σω.2) ∧
      ProgFresh (codeK pk fuel st (layAlg C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2)
        (saltsOf σω.1)) [] (List.ofFn σω.2))
    (fun σω r hs => hag st wt hprem r σω.1 σω.2 hs.1 hs.2.1 hs.2.2)
  refine key.trans ?_
  have hbad := avg_ind_and3_le (a := εr) (b := εd) (c := εl)
    (fun (σω : SaltRnd nF H L × (Fin B → Digest)) (r : Rand C₀ WR) =>
      ProgFresh (wholeProve C₀ pk fuel algOf nF H L st wt (r, σω.1)) [] (List.ofFn σω.2))
    (fun σω _ => ProgFresh (codeK pk fuel st dummy (saltsOf σω.1)) [] (List.ofFn σω.2))
    (fun σω r => ProgFresh (codeK pk fuel st
      (layAlg C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2) (saltsOf σω.1)) []
      (List.ofFn σω.2))
    (hfr st wt hprem.1) (by simpa only [avg_const] using hfd st wt hprem.1) (hfl st wt hprem)
  have hhid' := hhid st wt hprem D hD
  exact (add_le_add hbad hhid').trans_eq (by ring)

omit [Fintype Cf] [DecidableEq Cf] in
/-- **The bad records and the dishonest witnesses of the stream run**: at most the bad-record
bound plus the dishonest fraction plus the law error of `(β, γ)`. -/
theorem avg_badAtP_le (claimsOf : WitBG n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {εL εbad δBG : ℝ}
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAt C₀ NumOf rd dec rs Q Pq sc) nF H L B
      εbad)
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG) (st : KStmt) (wt : WitBG n w P)
    (hR : wholeRel C₀ NumOf claimsOf pk toC εL st wt) :
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
      badAtP C₀ NumOf rd toC dec rs Q Pq sc wt st.1
        (streamChal pk fuel dummy st.1 σω.1 σω.2)) ≤
      εbad + (εL + δBG) := by
  let f : Fp3Model × Fp3Model → ℝ := fun bg => DecodeZk.ind (¬ ∀ c : RunChal,
    (GoldilocksExt3.toModel c.stark.beta, GoldilocksExt3.toModel c.stark.gamma) = bg →
      HHonest (circOf C₀ NumOf (toC st.1 c)) (wt bg.1 bg.2).1 (wt bg.1 bg.2).2)
  have hf0 : ∀ a, 0 ≤ f a := fun a => DecodeZk.ind_nonneg _
  have hf1 : ∀ a, f a ≤ 1 := fun a => by
    show DecodeZk.ind _ ≤ 1
    unfold DecodeZk.ind
    split <;> norm_num
  have hpt : ∀ σω : SaltRnd nF H L × (Fin B → Digest),
      badAtP C₀ NumOf rd toC dec rs Q Pq sc wt st.1
          (streamChal pk fuel dummy st.1 σω.1 σω.2) ≤
        DecodeZk.ind (¬ FriGoodAt C₀ NumOf rd dec rs Q Pq sc
          (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) +
        f (GoldilocksExt3.toModel (streamChal pk fuel dummy st.1 σω.1 σω.2).stark.beta,
          GoldilocksExt3.toModel (streamChal pk fuel dummy st.1 σω.1 σω.2).stark.gamma) := by
    intro σω
    refine (DecodeZk.ind_mono fun h => ?_).trans (DecodeZk.ind_or_le _ _)
    rcases not_and_or.mp h with h | h
    · exact Or.inl h
    · exact Or.inr fun hall => h (hall _ rfl)
  have h1 := hbad st.1
  have h2 := hBG st.1 f hf0 hf1
  have h3 : avg f ≤ εL := hR.2.2
  refine (avg_mono hpt).trans ?_
  rw [avg_add]
  linarith

end Compose

end Cryptix.CertiFRI.Zk.WholeProof
