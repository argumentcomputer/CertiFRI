import CertiFriProofs.Exec.Zk.WholeProofZkMemoQuery
import CertiFriProofs.Exec.Zk.WholeProofHybrid
import CertiFriProofs.Exec.Zk.WholeProofMaskFloor

/-!
# The keyed memoized prover, the per-mask simulator and the hybrid step

The objects of `WholeProofZkMemo.lean`, with the hybrid argument of `WholeProofHybrid.lean`
restated for them.

## The statement, the witness, the prover

* `KStmt`: the claims and the node table `fx` of the key (key generation keeps the digest of
  every node of the fixed tree, `HidingProverKeyed.keygenTableOf`).
* `WitBG n w P`: the traces and initial accumulators of the batch model **at every pair of
  stage-2 challenges** `(β, γ)`, read in `Fp3Model`: the lookup columns and their accumulators are
  computed from `(β, γ)`. `witAt wt c` is the witness at the `(β, γ)` of the run challenges `c`.
* `wholeProveK`: the bytes of the memoized prover (`hidingSingleProveMOWith`) on the algebraic part
  `algOf wt r`, the salt tapes `saltsOf σ` and the table `fx`.

## The simulator

`wholeProofSimK` sees the statement `(cl, fx)` and the public maps `dummy`, `toC`, `dec`, `V`,
`lay`, `rd`; its randomness is a per-mask core sample `HCoreM rd (dec x)` for every record `x`,
the salt table and `B` digests. It reads the challenges `c` of the stream run on `dummy`
(`streamChal`, which is also the challenge prefix of the memoized code on any table,
`streamChal_eq_memo`), lays the per-mask simulated view `assembleM rd (dec x) (V x) (core x)`,
`x = toC c`, out as an algebraic part (`lay c`), and outputs the bytes and the programmed log of
the memoized code on it.

## The hybrid

* `algGap_mask`: at a record satisfying `HGoodM` and `FriGood`, with an honest witness, the honest
  view and the per-mask simulated view have the same law (`hiding_hvzk_heights_fri_mask`); the gap
  is otherwise at most `1`.
* `hvzk_of_layHybridK`: the lazily sampled keyed prover and the simulator differ by at most the
  layout hybrid `LayHybridCloseK … ε` plus the average over salts and answers of the indicator of
  a bad record or a dishonest witness at the stream run's `(β, γ)`.
* `layHybridCloseK_of_parts`: the layout hybrid from the freshness of the three stream runs
  (`RealFreshK`, `DummyFreshK`, `LayoutFreshK`), the agreement of fresh runs (`FreshAgreeK`) and
  the hidden-key bound (`HiddenUnhitK`).
* `realFreshK_of_shape`, `dummyFreshK_of_shape`: the freshness of the real and the dummy stream
  runs at the loss `epsStark 0 … + epsFri 0 …`, from the shape of the algebraic part and the cover
  of the fixed tree by the key's table (`avg_nfP_hidingSingleProveMOWith_total`).
-/

namespace CertiFri.Zk.WholeProof

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Oracle.Program CertiFri.P3
open CertiFri.P3.ByteOracle
open CertiFri.P3.ByteZk (progRun expect_eq_avg_progRun)
open CertiFri.Zk.HidingProver
open CertiFri.Zk.HidingHeights CertiFri.Zk.HidingHeightsMask
open CertiFri.Merkle (Matrix dimsOf)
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
def wholeProveK (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (nF H L : ℕ) :
    KStmt → WitBG n w P → Rand C WR × SaltRnd nF H L → OracleComp ByteAns ByteArray :=
  fun s wt ρ => codeK pk fuel s (algOf wt ρ.1) (saltsOf ρ.2)

/-- The honest view at the record `toC c`, with the witness at the `(β, γ)` of `c`. -/
noncomputable def viewAt (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β) (wt : WitBG n w P) (c : RunChal)
    (r : Rand C WR) : HView (dec (toC c)) β :=
  realView C (dec (toC c)) (V (toC c)) (witAt wt c).1 (witAt wt c).2 r

/-- **The per-mask simulator.** From the statement, a per-mask core sample for every record, the
salt table and `B` digests: read the challenges `c` of the stream run on `dummy`, lay the
per-mask simulated view at `toC c` out as an algebraic part, output the bytes and the programmed
log of the memoized code on it. -/
noncomputable def wholeProofSimK (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (rd : Fin n → Fin P → Prop) [DecidableRel rd] (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (nF H L B : ℕ) :
    KStmt → ((∀ x : Cf, HCoreM rd (dec x)) × SaltRnd nF H L × (Fin B → Digest)) →
      ByteArray × Log ByteAns :=
  fun s ρ =>
    let c := streamChal pk fuel dummy s.1 ρ.2.1 ρ.2.2
    progRun (codeK pk fuel s (lay c (assembleM rd (dec (toC c)) (V (toC c)) (ρ.1 (toC c))))
      (saltsOf ρ.2.1)) [] (List.ofFn ρ.2.2)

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

/-- `SameDims` gives `SameDimsK`. -/
theorem SameDims.toK {pk : ProvingKey} {a b : HidingAlg} (h : SameDims a b) : SameDimsK pk a b :=
  ⟨h.1, h.2.1, h.2.2.1, fun sr sched betas i _ => h.2.2.2 sr.ch sched betas i⟩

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
  progRun (wholeProveK C pk fuel algOf nF H L s wt (r, σ)) [] (List.ofFn ω)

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

/-- **The layout hybrid.** Under the premises, every distinguisher with at most `Q2` queries
separates the programmed keyed prover from the programmed memoized code on the layout of the
honest view (both averaged over salts, answers and algebraic randomness) by at most `ε`. -/
def LayHybridCloseK (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (nF H L B Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremisesK Rel C pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ D : ByteArray → OracleComp ByteAns Bool, (∀ π, (D π).QueryBound Q2) →
      |avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
          expect accept (D (realRunK C pk fuel algOf s wt r σω.1 σω.2).1)
            (realRunK C pk fuel algOf s wt r σω.1 σω.2).2)) -
        avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
          expect accept (D (layRunK C pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (layRunK C pk fuel dummy toC dec V lay s wt r σω.1 σω.2).2))| ≤ ε

/-- **Freshness of the keyed prover's stream run**: for every statement with a witness, the
programmed keyed prover repeats a query with probability at most `ε`. -/
def RealFreshK (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, Rel s wt →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
      DecodeZk.ind (¬ ProgFresh (wholeProveK C pk fuel algOf nF H L s wt (r, σω.1)) []
        (List.ofFn σω.2)))) ≤ ε

/-- **Freshness of the stream run on `dummy`** at every statement with a witness. -/
def DummyFreshK (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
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
    ∀ r σ ω, ProgFresh (wholeProveK C pk fuel algOf nF H L s wt (r, σ)) [] (List.ofFn ω) →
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

/-! ## The composition -/

section Composition

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

/-- The indicator of a bad record or a dishonest witness at the challenges `c`. -/
noncomputable def badAt (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (rd : Fin n → Fin P → Prop) [DecidableRel rd] (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (rs : Cf → List (ℕ × Fp3Model)) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) (wt : WitBG n w P)
    (c : RunChal) : ℝ :=
  DecodeZk.ind (¬ (FriGoodAtM C rd dec rs Q Pq sc (toC c) ∧
    HHonest C (witAt wt c).1 (witAt wt c).2))

/-- **The keyed prover against the per-mask simulator, from the layout hybrid.** If the keyed
prover makes at most `N ≤ B` queries, then under the premises every distinguisher with at most
`Q2` queries separates the lazily sampled keyed prover from `wholeProofSimK` by at most the
layout hybrid's `ε` plus the average, over salts and answers, of `badAt` at the challenges of
the stream run on `dummy`: the lazily sampled prover is its programmed run on `B` uniform answers
(`expect_eq_avg_progRun`); the layout run of the honest view and the simulator differ, at fixed
salts and answers, only in the law of the view at the record `toC c` (`algGap_mask`). -/
theorem hvzk_of_layHybridK (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (hC : HShapeOk C) (hR : 0 < R)
    (rd : Fin n → Fin P → Prop) [DecidableRel rd] (hread : ReadsOnly C rd) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg)
    (toC : RunChal → Cf) (dec : Cf → HChal C WR) (rs : Cf → List (ℕ × Fp3Model))
    (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (sc : Cf → Fin R → Fp3Model) {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) {N Q2 : ℕ} {ε : ℝ}
    (hq : ∀ st wt ρ, (wholeProveK C pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hhyb : LayHybridCloseK Rel C pk fuel algOf dummy toC dec (friV rs cw Q Pq sc er) lay pub
      nF H L B Q2 ε)
    (st : KStmt) (wt : WitBG n w P)
    (hprem : CompPremisesK Rel C pk fuel algOf dummy toC dec (friV rs cw Q Pq sc er) lay pub st
      wt)
    (D : ByteArray → OracleComp ByteAns Bool) (hD : ∀ π, (D π).QueryBound Q2) :
    |avg (fun ρ : Rand C WR × SaltRnd nF H L => expect (fun π P => expect accept (D π) P)
        (wholeProveK C pk fuel algOf nF H L st wt ρ) []) -
      avg (fun ρ' => expect accept
        (D (wholeProofSimK C rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B st
          ρ').1)
        (wholeProofSimK C rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B st
          ρ').2)| ≤
      ε + avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        badAt C rd toC dec rs Q Pq sc wt (streamChal pk fuel dummy st.1 σω.1 σω.2)) := by
  set V := friV rs cw Q Pq sc er with hV
  let T : (σω : SaltRnd nF H L × (Fin B → Digest)) →
      HView (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) β → ℝ := fun σω v =>
    expect accept (D (progRun (codeK pk fuel st (lay (streamChal pk fuel dummy st.1 σω.1 σω.2)
        v) (saltsOf σω.1)) [] (List.ofFn σω.2)).1)
      (progRun (codeK pk fuel st (lay (streamChal pk fuel dummy st.1 σω.1 σω.2) v)
        (saltsOf σω.1)) [] (List.ofFn σω.2)).2
  have hT0 : ∀ σω v, 0 ≤ T σω v := fun _ _ => expect_nonneg_of accept_nonneg _ _
  have hT1 : ∀ σω v, T σω v ≤ 1 := fun _ _ => expect_le_one_of accept_le_one _ _
  have hreal : avg (fun ρ : Rand C WR × SaltRnd nF H L =>
      expect (fun π P => expect accept (D π) P) (wholeProveK C pk fuel algOf nF H L st wt ρ) []) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
        expect accept (D (realRunK C pk fuel algOf st wt r σω.1 σω.2).1)
          (realRunK C pk fuel algOf st wt r σω.1 σω.2).2)) := by
    have e : ∀ ρ : Rand C WR × SaltRnd nF H L,
        expect (fun π P => expect accept (D π) P) (wholeProveK C pk fuel algOf nF H L st wt ρ)
          [] = avg (fun ω : Fin B → Digest =>
            expect accept (D (realRunK C pk fuel algOf st wt ρ.1 ρ.2 ω).1)
              (realRunK C pk fuel algOf st wt ρ.1 ρ.2 ω).2) := fun ρ =>
      expect_eq_avg_progRun (fun π P => expect accept (D π) P) _ N B (hq st wt ρ) hNB []
    refine (congrArg avg (funext e)).trans ?_
    exact avg_swap3 (fun r σ ω => expect accept (D (realRunK C pk fuel algOf st wt r σ ω).1)
      (realRunK C pk fuel algOf st wt r σ ω).2)
  have hsim : avg (fun ρ' : (∀ x : Cf, HCoreM rd (dec x)) × SaltRnd nF H L × (Fin B → Digest) =>
      expect accept (D (wholeProofSimK C rd pk fuel dummy toC dec V lay nF H L B st ρ').1)
        (wholeProofSimK C rd pk fuel dummy toC dec V lay nF H L B st ρ').2) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        avg (fun core : HCoreM rd (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) =>
          T σω (assembleM rd (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2)))
            (V (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) core))) := by
    refine (avg_prod _).trans ((avg_comm _).trans (congrArg avg (funext fun σω => ?_)))
    exact avg_pi_eval (F := fun x => HCoreM rd (dec x))
      (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))
      (fun core => T σω (assembleM rd (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2)))
        (V (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) core))
  have hlayT : avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
      expect accept (D (layRunK C pk fuel dummy toC dec V lay st wt r σω.1 σω.2).1)
        (layRunK C pk fuel dummy toC dec V lay st wt r σω.1 σω.2).2)) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
        T σω (viewAt C toC dec V wt (streamChal pk fuel dummy st.1 σω.1 σω.2) r))) := rfl
  have hgap : |avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
      T σω (viewAt C toC dec V wt (streamChal pk fuel dummy st.1 σω.1 σω.2) r))) -
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        avg (fun core : HCoreM rd (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) =>
          T σω (assembleM rd (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2)))
            (V (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) core)))| ≤
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        badAt C rd toC dec rs Q Pq sc wt (streamChal pk fuel dummy st.1 σω.1 σω.2)) :=
    (abs_avg_sub_le_avg _ _).trans (avg_mono fun σω =>
      algGap_mask C hC hR rd hread dec rs cw Q Pq sc er
        (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))
        (witAt wt (streamChal pk fuel dummy st.1 σω.1 σω.2)) (T σω) (hT0 σω) (hT1 σω))
  have hh := hhyb st wt hprem D hD
  rw [hlayT] at hh
  rw [hreal, hsim]
  exact (abs_sub_le _ _ _).trans (add_le_add hh hgap)

omit [Fintype Cf] [DecidableEq Cf] in
/-- **The layout hybrid from freshness, agreement and hidden keys.** -/
theorem layHybridCloseK_of_parts (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) {β : Type}
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) {Q2 : ℕ} {εr εd εl εh : ℝ}
    (hfr : RealFreshK Rel C pk fuel algOf nF H L B εr)
    (hfd : DummyFreshK Rel pk fuel dummy nF H L B εd)
    (hfl : LayoutFreshK Rel C pk fuel algOf dummy toC dec V lay pub nF H L B εl)
    (hag : FreshAgreeK Rel C pk fuel algOf dummy toC dec V lay pub M H₁ H₂)
    (hhid : HiddenUnhitK Rel C pk fuel algOf dummy toC dec V lay pub M H₁ H₂ Q2 εh) :
    LayHybridCloseK Rel C pk fuel algOf dummy toC dec V lay pub nF H L B Q2
      (εr + εd + εl + εh) := by
  intro st wt hprem D hD
  have key := abs_avg_accept_sub_le₂ D
    (fun (σω : SaltRnd nF H L × (Fin B → Digest)) (r : Rand C WR) =>
      realRunK C pk fuel algOf st wt r σω.1 σω.2)
    (fun σω r => layRunK C pk fuel dummy toC dec V lay st wt r σω.1 σω.2)
    (fun σω r => M st wt r σω.1 σω.2) (fun σω r => H₁ st wt r σω.1 σω.2)
    (fun σω r => H₂ st wt r σω.1 σω.2)
    (fun σω r =>
      ProgFresh (wholeProveK C pk fuel algOf nF H L st wt (r, σω.1)) [] (List.ofFn σω.2) ∧
      ProgFresh (codeK pk fuel st dummy (saltsOf σω.1)) [] (List.ofFn σω.2) ∧
      ProgFresh (codeK pk fuel st (layAlgK C pk fuel dummy toC dec V lay st wt r σω.1 σω.2)
        (saltsOf σω.1)) [] (List.ofFn σω.2))
    (fun σω r hs => hag st wt hprem r σω.1 σω.2 hs.1 hs.2.1 hs.2.2)
  refine key.trans ?_
  have hbad := avg_ind_and3_le (a := εr) (b := εd) (c := εl)
    (fun (σω : SaltRnd nF H L × (Fin B → Digest)) (r : Rand C WR) =>
      ProgFresh (wholeProveK C pk fuel algOf nF H L st wt (r, σω.1)) [] (List.ofFn σω.2))
    (fun σω _ => ProgFresh (codeK pk fuel st dummy (saltsOf σω.1)) [] (List.ofFn σω.2))
    (fun σω r => ProgFresh (codeK pk fuel st
      (layAlgK C pk fuel dummy toC dec V lay st wt r σω.1 σω.2) (saltsOf σω.1)) []
      (List.ofFn σω.2))
    (hfr st wt hprem.1) (by simpa only [avg_const] using hfd st wt hprem.1) (hfl st wt hprem)
  have hhid' := hhid st wt hprem D hD
  exact (add_le_add hbad hhid').trans_eq (by ring)

end Composition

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

/-- **`RealFreshK` from the shape of the algebraic parts**, for a relation whose statements carry
a table covering the fixed tree. -/
theorem realFreshK_of_shape (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) {N h LS NN hF LSF NNF nR TS : ℕ}
    (hq : ∀ st wt ρ, (wholeProveK C pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L)
    (hs : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2) :
    RealFreshK Rel C pk fuel algOf nF H L B
      (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS) := by
  intro st wt hR
  refine (avg_swap3 (fun (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) =>
    DecodeZk.ind (¬ ProgFresh (wholeProveK C pk fuel algOf nF H L st wt (r, σ)) []
      (List.ofFn ω)))).symm.trans_le ?_
  rw [avg_prod]
  refine (avg_mono fun r => ?_).trans (le_of_eq (avg_const _))
  refine le_of_eq_of_le (congrArg avg (funext fun σ => avg_not_progFresh_eq_nfP _
    (hq st wt (r, σ)) hNB)) ?_
  exact avg_nfP_codeK_le pk (algOf wt r) st fuel hfuel hH hL (hs wt r) hnR (hcov st wt hR)

/-- **`DummyFreshK` from the shape of the dummy.** -/
theorem dummyFreshK_of_shape (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) {N h LS NN hF LSF NNF nR TS : ℕ}
    (hq : ∀ st (σ : SaltRnd nF H L), (codeK pk fuel st dummy (saltsOf σ)).QueryBound N)
    (hNB : N ≤ B) (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L)
    (hs : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2) :
    DummyFreshK Rel pk fuel dummy nF H L B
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

end CertiFri.Zk.WholeProof
