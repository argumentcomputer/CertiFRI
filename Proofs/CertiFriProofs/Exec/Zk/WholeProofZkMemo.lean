import CertiFriProofs.Exec.Zk.WholeProofZkMemoHybrid
import CertiFriProofs.Exec.Zk.WholeProofZkMemoGood

/-!
# Zero knowledge of the whole hiding single proof: the keyed memoized prover

This file states and proves the whole-proof zero-knowledge theorem for hiding single proofs
(`nizk_hidingSingleMemo`, `nizk_hidingSingleMemo_shape`, `nizk_hidingSingleMemo_loss`) for the
keyed memoized prover. It supersedes `WholeProofZk.nizk_hidingSingle` and
`nizk_hidingSingle_preset`, three of whose hypotheses the model cannot meet.

## Why the old statement is replaced

Three hypotheses of `nizk_hidingSingle[_preset]` are false for the model; the negative results are
proved and pinned in `Audit128.ZeroKnowledge`:

* `ProverUnpredictable … wholeProve …` and `SimUnpredictable … wholeProofSim …` at the preset loss
  `unpredLoss`: false whenever the system has preprocessed traces
  (`not_proverUnpredictable_preset`, `not_simUnpredictable_preset`). Every run of `wholeProve` and
  of `wholeProofSim` opens the public fixed tree and logs one of its `2 ^ t` leaf keys.
* `SaltedFsComposition` through `RealFresh`, `DummyFresh`, `LayoutFresh` below `1`: the unmemoized
  prover `hidingSingleProofO` repeats queries, so its programmed runs are never fresh
  (`not_progFresh_hidingSingleProofO`); `FreshAgree`, `HiddenUnhit` are then vacuous
  (`freshAgree_of_not_progFresh`, `hiddenUnhit_false`).
* `WholeBadBound … (FriGoodAt …)` at `badLoss`: false at a record with a layer below
  `2 · [K : F] + |ptSetL|` rows (`not_wholeBadBound_of_count`, `not_wholeBadBound_of_small`,
  `not_wholeBadBound_preset_of_count`); with more than `16` distinct heights the old mask count
  `HGood.mask_count` fails at every record for `compact400KBBalanced` and `compact400KBFast`.

## The restated theorem

* **Prover.** `wholeProveK`: the memoized prover `hidingSingleProveMOWith`, which computes every
  value once and reads the fixed tree from the key's node table; it equals the honest single proof
  on every oracle agreeing with key generation (`progRun_hidingSingleProveMOWith_keyed`).
* **Game.** `keyedA1 ms A1`: key generation with its table (`keygenTableOf ms`), then the
  adversary on the generated root; the statement is the claims with the table. The real and
  simulated games are `realGame`, `simGame` of `Oracle.Program` at this first phase, so the honest
  prover and the simulator run from key generation's log extended by the adversary's queries.
* **Witness.** `WitBG`: the traces and accumulators at every pair of stage-2 challenges `(β, γ)`;
  the relation `relK` asks the claims, a table covering the fixed tree, and an honest witness at
  all but a fraction `εL` of the pairs (LogUp has no honest stage-2 trace where a denominator
  vanishes).
* **Simulator.** `wholeProofSimK` takes the statement `(cl, fx)`, the public maps `dummy`, `toC`,
  `dec`, `V`, `lay`, the mask reading `rd`, a per-mask core sample `HCoreM rd (dec x)` per record,
  the salt table and `B` digests. It never takes the witness (its type has none).
* **Algebraic step.** The per-mask theorem `hiding_hvzk_heights_mask` with the shipped reading
  `rdAdj`, whose count `maskCountP_of_check_shape` follows from `ZkKey.check` and the accepted
  shape for any number of heights.

## The bound

`nizk_hidingSingleMemo`:
`|realGame − simGame| ≤ (εr + εd + εl + εh) + (εbad + (εL + δBG)) + (treeQ hfix + Q1) (δP + δS)`,
`Q1`, `Q2` the query bounds of the two adversary phases (`Q2` enters through `εh`), `treeQ hfix`
the queries of key generation. `nizk_hidingSingleMemo_shape` discharges `εr`, `εd` and the
query bound: `εr = εd = epsMemo q fuel h LS NN hF LSF NNF nR TS`. `nizk_hidingSingleMemo_loss`
also discharges `εbad = algBad kOpen + 2 / p³ + lawLoss …` (`wholeBadBound_memo`) and states the
bound in closed form, `memoZkLoss`: explicit in `Q1`, `Q2` and the salt space
`|Wire.Salt| = 2 ^ 128` (`card_wire_salt`). The loss does not depend on the number `P` of boundary
masks: the per-mask simulator samples each mask on its own point set, and the mask count is a
condition per mask (`HGoodM.mask_count`).

## The salt length

With `s`-byte salts, `|Salt| = 2 ^ (8 s)`. The terms of `memoZkLoss` linear in the queries are
`(Q1 + treeQ hfix) · 2 · unpredLossK` and the `Q2` part of `hiddenLoss`, `2 · Q2 · U / 2^(8s)`;
with `unpredLossK ≈ LS / 2^(8s)` and `U ≤ LS` they are at most `(Q1 + Q2) · 2 LS / 2^(8s)`:
**per query, `λ ≈ 8s − log₂(LS) − 1`**. At the largest hiding trace (`2²⁶` rows, `logBlowup = 4`,
first domain `2³⁰`, at every hiding preset) the salted inputs number
`LS ≤ 3 · 2³¹ + 2²⁹ ≈ 2^32.65` (three input trees of `2 · 2³⁰`, folding trees of fewer than
`2²⁹`), so `λ ≈ 8s − 33.65`. The query-free term `ε₀` is three freshness losses `epsMemo` (their
salted parts, `3 · 2³¹ · 3 · treeQ 30` for the STARK part and `nR · 2 · 2²⁷ · friM` for the folding
part, `nR = 6`, grinding fuel `2³²`) and the hidden leaves at `M ≈ 2 · LS + 16 · fuel` log
entries: `ε₀ ≈ 2^71.0 / 2^(8s)`.

| salt bytes | `λ` per query | `ε₀` |
|---|---|---|
| 16 (shipped) | 94.3 | 2^-57.0 |
| 20 | 126.3 | 2^-89.0 |
| 21 | 134.3 | 2^-97.0 |
| 24 | 158.3 | 2^-121.0 |
| 25 | 166.3 | 2^-129.0 |

21 bytes is the shortest salt with at least 128 bits per query, and 25 bytes also brings `ε₀`
below `2⁻¹²⁸` (as in `docs/hiding-zero-knowledge.md`; `ε₀` is larger here by the grinding
queries the freshness bound counts). The arithmetic is checked in
`CertiFriTest/Stark/V6ZkWholeProofZkMemo.lean`.

## The hypotheses of `nizk_hidingSingleMemo_loss`

Shape conditions, each with a runnable counterpart in
`CertiFriTest/Stark/V6ZkWholeProofZkMemo.lean` (`ultra_compact_400kb_zk`; preset arithmetic at
`compact400KBBalanced`, `compact400KBFast`):

* `DimsLe` (`hdl`, `hdlD`), `MemoShape` (`hms`, `hmsD`: the tree conditions from the heights,
  `starkTreesOk_of_heights`, `friTreesOk_of_heights`; the claim shape; `InputHeightsOk`,
  `RoundHeightsOk`), the fixed height `hh`, `hfuel`, and the dummy's claim shape (`hshD`,
  `hround`); `hgood`, reduced to `ShippedShapeM` (layer count and floor, both checked) by
  `ByteZk.heightsFriGoodM_of_not_bad`.
* Parameters: `hB`, `hBD` (the simulator's stream length `B`), `hH`, `hL`, `hnR` (the salt table),
  `hεL`, `htoAlg` (the record reading), the dummy's query counts `hM`, `hMS`, `hMP`, `hQc`.

The interface of the concrete algebraic part (`algOf`, `dummy`, `lay`, `pub`, the model `C`):

* `HShapeOk C`, `ReadsOnly C rdAdj`: the model of the batch, whose circuit `c` reads masks `c`,
  `c − 1`.
* `AlgRealizesRunK`: the algebraic part of the memoized proof is `pub c` of the honest view at the
  run's challenges `c`, the witness at the run's `(β, γ)`.
* `LayOpensK`: a layout that draws `c` opens its view.
* `ClaimShapeEq`, `SameDimsK`: the layout's claims have the honest claim shape, and its groups the
  honest dimensions (the folding rounds under that claim-shape premise). Satisfiable:
  `ClaimShapeEq.refl`, `SameDimsK.refl`.

The probabilistic and deterministic residuals, named:

* `LayoutFreshK` at `epsMemo`: the layout run is fresh. Expected by the argument of
  `avg_nfP_codeK_le`; the layout depends on the salts only through the challenges of the dummy
  run, so the average over the salts is not that of a fixed algebraic part.
* `FreshAgreeK`: fresh runs of equal dimensions consume the same answers at the same positions.
  No longer vacuous: the keyed prover is fresh except with probability `epsMemo`
  (`realFreshK_of_shape`), unlike `not_progFresh_hidingSingleProofO`.
* `HiddenUnhitK` at `hiddenLoss`: its structural half is that the hidden keys are the unopened
  salted leaf inputs, whose salt coordinates enter neither the bytes nor the middle log of a
  fresh run; its counting half is `avg_prob_hidden_le`.
* `StreamBGLaw`: the law of `(β, γ)`, two extension draws from the anchored state after the
  stage-1 commitment, as `lawZ` for `ζ`.
* `ProverUnpredictable`, `SimUnpredictable` at `unpredLossK`: the counterexample of
  `not_proverUnpredictable_preset` does not apply, since with a covering table the memoized
  openings make no query (`inputsPhaseFresh_zero`); a fixed key is then logged only as one of the
  prover's own salted inputs (uniform salt) or as an input starting with a fresh answer.
-/

namespace CertiFri.Zk.WholeProof

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Oracle.Program CertiFri.P3
open CertiFri.P3.ByteOracle
open CertiFri.P3.ByteZk (progRun)
open CertiFri.Zk.HidingProver
open CertiFri.Zk.HidingHeights CertiFri.Zk.HidingHeightsMask
open CertiFri.Merkle (Matrix dimsOf)
open Polynomial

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

variable {Cf : Type}

/-- **The bad records and the dishonest witnesses of the stream run**: at most the bad-record
bound plus the dishonest fraction plus the law error of `(β, γ)`. -/
theorem avg_badAt_le (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : WitBG n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (rd : Fin n → Fin P → Prop) [DecidableRel rd] (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (rs : Cf → List (ℕ × Fp3Model)) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {εL εbad δBG : ℝ}
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAtM C rd dec rs Q Pq sc) nF H L B εbad)
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG) (st : KStmt) (wt : WitBG n w P)
    (hR : relK C claimsOf pk εL st wt) :
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
      badAt C rd toC dec rs Q Pq sc wt (streamChal pk fuel dummy st.1 σω.1 σω.2)) ≤
      εbad + (εL + δBG) := by
  let f : Fp3Model × Fp3Model → ℝ := fun bg =>
    DecodeZk.ind (¬ HHonest C (wt bg.1 bg.2).1 (wt bg.1 bg.2).2)
  have hf0 : ∀ a, 0 ≤ f a := fun a => DecodeZk.ind_nonneg _
  have hf1 : ∀ a, f a ≤ 1 := fun a => by
    show DecodeZk.ind _ ≤ 1
    unfold DecodeZk.ind
    split <;> norm_num
  have hpt : ∀ σω : SaltRnd nF H L × (Fin B → Digest),
      badAt C rd toC dec rs Q Pq sc wt (streamChal pk fuel dummy st.1 σω.1 σω.2) ≤
        DecodeZk.ind (¬ FriGoodAtM C rd dec rs Q Pq sc
          (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) +
        f (GoldilocksExt3.toModel (streamChal pk fuel dummy st.1 σω.1 σω.2).stark.beta,
          GoldilocksExt3.toModel (streamChal pk fuel dummy st.1 σω.1 σω.2).stark.gamma) :=
    fun σω => (DecodeZk.ind_mono fun h => not_and_or.mp h).trans (DecodeZk.ind_or_le _ _)
  have h1 := hbad st.1
  have h2 := hBG st.1 f hf0 hf1
  have h3 : avg f ≤ εL := hR.2.2
  refine (avg_mono hpt).trans ?_
  rw [avg_add]
  linarith

end Rel

/-! ## Honest-verifier zero knowledge of the keyed prover -/

section Hvzk

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

/-- **HVZK of the keyed memoized prover against the per-mask simulator.** From a query bound
`N ≤ B`, the layout links (`AlgRealizesRunK`, `LayOpensK`, `SameDims`), the parts of the layout
hybrid (freshness, agreement of fresh runs, hidden keys), the bad-record bound with per-mask
point sets and the law of the stage-2 challenges. -/
theorem hvzkRom_hidingSingleMemo (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (hC : HShapeOk C) (hR : 0 < R) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (hread : ReadsOnly C rd) (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ)
    (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C WR → HidingAlg)
    (dummy : HidingAlg) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    {N Q2 : ℕ} {εr εd εl εh εbad δBG : ℝ}
    (hq : ∀ st wt ρ, (wholeProveK C pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hreal : ∀ st wt, relK C claimsOf pk εL st wt →
      AlgRealizesRunK C pk fuel algOf st toC dec (friV rs cw Q Pq sc er) pub wt)
    (hlay : ∀ st, LayOpensK C pk fuel st toC dec lay pub)
    (hdimR : ∀ wt r c v,
      ClaimShapeEq pk (algOf wt r) (lay c v) ∧ SameDimsK pk (algOf wt r) (lay c v))
    (hdimD : ∀ c v, ClaimShapeEq pk dummy (lay c v) ∧ SameDimsK pk dummy (lay c v))
    (hfr : RealFreshK (relK C claimsOf pk εL) C pk fuel algOf nF H L B εr)
    (hfd : DummyFreshK (relK C claimsOf pk εL) pk fuel dummy nF H L B εd)
    (hfl : LayoutFreshK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub nF H L B εl)
    (hag : FreshAgreeK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub M H₁ H₂)
    (hhid : HiddenUnhitK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub M H₁ H₂ Q2 εh)
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAtM C rd dec rs Q Pq sc) nF H L B εbad)
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG) :
    HvzkRom (relK C claimsOf pk εL) (wholeProveK C pk fuel algOf nF H L)
      (wholeProofSimK C rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B) Q2
      ((εr + εd + εl + εh) + (εbad + (εL + δBG))) := by
  intro st wt hRel D hD
  have hprem : CompPremisesK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub st wt :=
    ⟨hRel, hreal st wt hRel, hlay st, hdimR wt, hdimD⟩
  have hhyb := layHybridCloseK_of_parts (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
    (friV rs cw Q Pq sc er) lay pub M H₁ H₂ hfr hfd hfl hag hhid
  refine (hvzk_of_layHybridK (relK C claimsOf pk εL) C hC hR rd hread pk fuel algOf dummy toC
    dec rs cw Q Pq sc er lay pub hq hNB hhyb st wt hprem D hD).trans ?_
  exact add_le_add le_rfl
    (avg_badAt_le C claimsOf pk fuel dummy rd toC dec rs Q Pq sc hbad hBG st wt hRel)

end Hvzk

/-! ## The bad-record bound of the per-mask records -/

section Bad

variable {nF H L B : ℕ} {Cf : Type}

/-- The law error of the memoized prover's stream challenges (`streamAlgLaw_memo`). -/
noncomputable def lawLoss (fuel kOpen Mz MS MP C1 : ℕ) : ℝ :=
  deltaZ Mz + (deltaS kOpen MS C1 + deltaP fuel MP + epsP kOpen MS C1) + epsD Mz +
    (epsD Mz + epsD (Mz + extQ) + epsD Mz)

/-- **The bad-record bound from the shape of the dummy.** Every good-record predicate `Good` that
holds at each record whose algebraic sample is neither `AlgBad` nor `BetaBad` (for the per-mask
records `FriGoodAtM C rdAdj …` this is `ByteZk.heightsFriGoodM_of_not_bad` under
`ShippedShapeM`) fails at the stream run's record with probability at most
`algBad kOpen + 2 / p³ + lawLoss …`, under the query counts and claim shapes of the plain code on
`dummy` (`streamAlgLaw_memo`). -/
theorem wholeBadBound_memo {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) (toC : RunChal → Cf) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Good : Cf → Prop)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) → Good x)
    (Mz MS MP C1 Qc : ℕ) (hfuel : fuel < Goldilocks.order)
    (htoAlg : ∀ c, toAlg (toC c) = algSampleRC kOpen c) {N : ℕ}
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
  refine wholeBadBound_of_law oR pk fuel dummy toC toAlg Good hgood fun cl f hf0 hf1 => ?_
  have h := streamAlgLaw_memo pk dummy fuel kOpen Mz MS MP C1 Qc hfuel toC toAlg htoAlg hQ hNB
    hM hMS hMP hshape hround hQc cl f hf0 hf1
  simp only [streamChalMO_eq] at h
  exact h

end Bad

/-! ## The keyed game -/

section Game

variable {n w P : ℕ}

/-- **The first phase of the keyed game**: key generation keeping the node table of the fixed
tree over `ms`, then the adversary on the generated root; the statement is the adversary's
claims with the table. -/
def keyedA1 (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt16))) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St)) :
    OracleComp ByteAns (KStmt × WitBG n w P × St) :=
  (HidingProverKeyed.keygenTableOf ms).bind fun dt =>
    (A1 dt.1).bind fun z => .pure ((z.1, dt.2), z.2.1, z.2.2)

/-- Key generation makes at most `treeQ hfix` queries, `hfix` a bound on the fixed tree's height. -/
theorem qb_keygenTableOf (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt16))) {hfix : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) :
    (HidingProverKeyed.keygenTableOf ms).QueryBound (treeQ hfix) :=
  (qb_nodeFromTO .v6ZkBatch saltedEntriesBytes ms _ 0 0).mono (nodeQ_le_treeQ hh)

/-- The keyed first phase makes at most `treeQ hfix + Q1` queries. -/
theorem qb_keyedA1 (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt16))) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St)) {hfix Q1 : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) (hA1 : ∀ d, (A1 d).QueryBound Q1) :
    (keyedA1 ms A1).QueryBound (treeQ hfix + Q1) :=
  (qb_keygenTableOf ms hh).bind fun dt =>
    ((hA1 dt.1).bind fun _ => queryBound_pure _ 0).mono (by omega)

end Game

/-! ## The theorem -/

section Main

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

open Classical in
/-- **Zero knowledge of the whole hiding single proof, keyed and memoized.** Against an adversary
whose first phase, run after key generation (`keyedA1`), makes at most `Q1` queries and whose
second at most `Q2`, the real game of the keyed memoized prover and the simulated game of the
per-mask simulator `wholeProofSimK`, which sees the statement `(claims, table)` and never the
witness, differ by at most
`(εr + εd + εl + εh) + (εbad + (εL + δBG)) + (treeQ hfix + Q1) (δP + δS)`. -/
theorem nizk_hidingSingleMemo (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (hC : HShapeOk C) (hR : 0 < R) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (hread : ReadsOnly C rd) (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ)
    (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C WR → HidingAlg)
    (dummy : HidingAlg) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt16))) {N Q1 Q2 hfix : ℕ}
    {εr εd εl εh εbad δBG δP δS : ℝ}
    (hq : ∀ st wt ρ, (wholeProveK C pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hreal : ∀ st wt, relK C claimsOf pk εL st wt →
      AlgRealizesRunK C pk fuel algOf st toC dec (friV rs cw Q Pq sc er) pub wt)
    (hlay : ∀ st, LayOpensK C pk fuel st toC dec lay pub)
    (hdimR : ∀ wt r c v,
      ClaimShapeEq pk (algOf wt r) (lay c v) ∧ SameDimsK pk (algOf wt r) (lay c v))
    (hdimD : ∀ c v, ClaimShapeEq pk dummy (lay c v) ∧ SameDimsK pk dummy (lay c v))
    (hfr : RealFreshK (relK C claimsOf pk εL) C pk fuel algOf nF H L B εr)
    (hfd : DummyFreshK (relK C claimsOf pk εL) pk fuel dummy nF H L B εd)
    (hfl : LayoutFreshK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub nF H L B εl)
    (hag : FreshAgreeK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub M H₁ H₂)
    (hhid : HiddenUnhitK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub M H₁ H₂ Q2 εh)
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAtM C rd dec rs Q Pq sc) nF H L B εbad)
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG)
    (hP : ProverUnpredictable (relK C claimsOf pk εL) (wholeProveK C pk fuel algOf nF H L) δP)
    (hS : SimUnpredictable (relK C claimsOf pk εL)
      (wholeProofSimK C rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B) δS)
    (hε : 0 ≤ (εr + εd + εl + εh) + (εbad + (εL + δBG))) (hδP : 0 ≤ δP) (hδS : 0 ≤ δS)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (relK C claimsOf pk εL) (keyedA1 ms A1) A2 (wholeProveK C pk fuel algOf nF H L) -
      simGame (relK C claimsOf pk εL) (keyedA1 ms A1) A2
        (wholeProofSimK C rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)| ≤
      ((εr + εd + εl + εh) + (εbad + (εL + δBG))) + (treeQ hfix + Q1 : ℕ) * (δP + δS) :=
  nizk_of_hvzkRom _ (keyedA1 ms A1) A2 _ _ (qb_keyedA1 ms A1 hh hA1) hA2
    (hvzkRom_hidingSingleMemo C hC hR rd hread claimsOf εL pk fuel algOf dummy toC dec rs cw Q
      Pq sc er lay pub M H₁ H₂ hq hNB hreal hlay hdimR hdimD hfr hfd hfl hag hhid hbad hBG)
    hP hS hε hδP hδS

open Classical in
/-- **Zero knowledge of the whole hiding single proof, with the query bound and the freshness of
the real and the dummy runs discharged.** `nizk_hidingSingleMemo` where the query bound follows
from the dimension bounds `DimsLe … hD nR TS` (`qb_hidingSingleProveMOWith`, `B ≥ memoQ`), and
`RealFreshK`, `DummyFreshK` hold at `epsMemo` from the shape conditions `MemoShape` of every
algebraic part `algOf wt r` and of `dummy` (`realFreshK_of_shape`, `dummyFreshK_of_shape`). -/
theorem nizk_hidingSingleMemo_shape (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (hC : HShapeOk C) (hR : 0 < R) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (hread : ReadsOnly C rd) (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ)
    (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C WR → HidingAlg)
    (dummy : HidingAlg) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt16)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF : ℕ} {εl εh εbad δBG δP δS : ℝ}
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hB : memoQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hreal : ∀ st wt, relK C claimsOf pk εL st wt →
      AlgRealizesRunK C pk fuel algOf st toC dec (friV rs cw Q Pq sc er) pub wt)
    (hlay : ∀ st, LayOpensK C pk fuel st toC dec lay pub)
    (hdimR : ∀ wt r c v,
      ClaimShapeEq pk (algOf wt r) (lay c v) ∧ SameDimsK pk (algOf wt r) (lay c v))
    (hdimD : ∀ c v, ClaimShapeEq pk dummy (lay c v) ∧ SameDimsK pk dummy (lay c v))
    (hfl : LayoutFreshK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub nF H L B εl)
    (hag : FreshAgreeK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub M H₁ H₂)
    (hhid : HiddenUnhitK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub M H₁ H₂ Q2 εh)
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAtM C rd dec rs Q Pq sc) nF H L B εbad)
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG)
    (hP : ProverUnpredictable (relK C claimsOf pk εL) (wholeProveK C pk fuel algOf nF H L) δP)
    (hS : SimUnpredictable (relK C claimsOf pk εL)
      (wholeProofSimK C rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B) δS)
    (hε : 0 ≤ (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
      epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS + εl + εh) +
        (εbad + (εL + δBG)))
    (hδP : 0 ≤ δP) (hδS : 0 ≤ δS)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (relK C claimsOf pk εL) (keyedA1 ms A1) A2 (wholeProveK C pk fuel algOf nF H L) -
      simGame (relK C claimsOf pk εL) (keyedA1 ms A1) A2
        (wholeProofSimK C rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)| ≤
      ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
          epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS + εl + εh) +
        (εbad + (εL + δBG))) + (treeQ hfix + Q1 : ℕ) * (δP + δS) := by
  have hq : ∀ st wt ρ, (wholeProveK C pk fuel algOf nF H L st wt ρ).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st wt ρ =>
    qb_hidingSingleProveMOWith (hdl wt ρ.1) (saltsOf ρ.2) st.1 fuel st.2
  have hqD : ∀ st (σ : SaltRnd nF H L), (codeK pk fuel st dummy (saltsOf σ)).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st σ =>
    qb_hidingSingleProveMOWith hdlD (saltsOf σ) st.1 fuel st.2
  have hcov : ∀ st wt, relK C claimsOf pk εL st wt →
      Cover (saltedMats pk.fixed pk.fixedSalt) st.2 := fun _ _ h => h.2.1
  exact nizk_hidingSingleMemo C hC hR rd hread claimsOf εL pk fuel algOf dummy toC dec rs cw Q
    Pq sc er lay pub M H₁ H₂ ms hq hB hreal hlay hdimR hdimD
    (realFreshK_of_shape _ C pk fuel algOf hq hB hfuel hH hL hms hnR hcov)
    (dummyFreshK_of_shape _ pk fuel dummy hqD hB hfuel hH hL hmsD hnR hcov)
    hfl hag hhid hbad hBG hP hS hε hδP hδS hh A1 A2 hA1 hA2

end Main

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

/-- The hidden-leaf term: the `U` unopened salted leaves are hidden keys of the log for the `Q2`
queries of the distinguisher and the `Mlog` entries of the log, on the real and the layout
side. -/
noncomputable def hiddenLoss (Q2 Mlog U : ℕ) : ℝ :=
  2 * (((Q2 : ℝ) + Mlog) * ((U : ℝ) / Fintype.card Wire.Salt))

/-- The unpredictability term of one side: a fixed query is one of the `LS` salted inputs with
a uniform salt, or one of the `NN + nT + 1` inputs that start with an answer digest or the
stage-1 commitment. -/
noncomputable def unpredLossK (LS NN nT : ℕ) : ℝ :=
  (LS : ℝ) / Fintype.card Wire.Salt + ((NN : ℝ) + nT + 1) / 2 ^ 256

theorem hiddenLoss_nonneg (Q2 Mlog U : ℕ) : 0 ≤ hiddenLoss Q2 Mlog U := by
  unfold hiddenLoss; positivity

theorem unpredLossK_nonneg (LS NN nT : ℕ) : 0 ≤ unpredLossK LS NN nT := by
  unfold unpredLossK; positivity

theorem card_wire_salt : Fintype.card Wire.Salt = 2 ^ 128 := Exec.card_salt16

/-- **The loss of keyed memoized whole-proof zero knowledge**, explicit in the query bounds `Q1`,
`Q2` of the adversary and in the salt space `|Wire.Salt| = 2 ^ 128` (`card_wire_salt`; an `s`-byte
salt gives `2 ^ (8 s)`), and independent of the number of boundary masks: three counted
freshness losses `epsMemo` (real, dummy, layout run), the hidden leaves, the bad records
(`algBad kOpen + 2 / p³ + lawLoss`), the dishonest fraction `εL` and the law error `δBG` of the
stage-2 challenges, and the unpredictability of both sides against the `treeQ hfix + Q1` queries
of key generation and the first phase. -/
noncomputable def memoZkLoss (q fuel h LS NN hF LSF NNF nR TS Q1 Q2 Mlog U hfix kOpen Mz MS MP
    C1 LSu NNu nT : ℕ) (εL δBG : ℝ) : ℝ :=
  ((epsMemo q fuel h LS NN hF LSF NNF nR TS + epsMemo q fuel h LS NN hF LSF NNF nR TS +
        epsMemo q fuel h LS NN hF LSF NNF nR TS + hiddenLoss Q2 Mlog U) +
      ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 + lawLoss fuel kOpen Mz MS MP C1) +
        (εL + δBG))) +
    ((treeQ hfix + Q1 : ℕ) : ℝ) * (unpredLossK LSu NNu nT + unpredLossK LSu NNu nT)

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

open Classical in
/-- **Zero knowledge of the whole hiding single proof with the closed-form loss.**
`nizk_hidingSingleMemo_shape` with the bad-record bound discharged (`wholeBadBound_memo`, from
`hgood` and the shape of `dummy`) and the remaining named obligations taken at their expected
losses: `LayoutFreshK` at `epsMemo`, `HiddenUnhitK` at `hiddenLoss Q2 Mlog U`, both
unpredictability bounds at `unpredLossK LSu NNu nT`. -/
theorem nizk_hidingSingleMemo_loss (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (hC : HShapeOk C) (hR : 0 < R) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (hread : ReadsOnly C rd) (claimsOf : WitBG n w P → ByteZk.Claims) {εL : ℝ} (hεL : 0 ≤ εL)
    (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C WR → HidingAlg)
    (dummy : HidingAlg) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt16)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF Mlog U LSu NNu nT : ℕ} {δBG : ℝ}
    {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Mz MS MP C1 Qc : ℕ)
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hB : memoQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hBD : proverQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) →
      FriGoodAtM C rd dec rs Q Pq sc x)
    (htoAlg : ∀ c, toAlg (toC c) = algSampleRC kOpen c)
    (hM : ∀ salts cl, (preZO pk dummy salts cl).QueryBound Mz) (hMS : Mz + extQ ≤ MS)
    (hMP : MS + (C1 + kOpen) * extQ + Qc ≤ MP)
    (hshD : ∀ x z, 2 ≤ Fri.tensorNumChallenges (mwOf pk dummy x z) ∧
      Fri.tensorNumChallenges (mwOf pk dummy x z) ≤ C1 ∧
      Fri.tensorNumChallenges (moOf pk dummy x z) = kOpen ∧
      (Fri.claimValues (clOf pk dummy x z)).toList ≠ [])
    (hround : ∀ x z,
      1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk dummy x z))).length)
    (hQc : ∀ (salts : HidingSalts) x z (t : Fri.TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
        [dummy.friRound (mkSR dummy x z).ch t #[] 0] (salts.fri 0)).QueryBound Qc)
    (hreal : ∀ st wt, relK C claimsOf pk εL st wt →
      AlgRealizesRunK C pk fuel algOf st toC dec (friV rs cw Q Pq sc er) pub wt)
    (hlay : ∀ st, LayOpensK C pk fuel st toC dec lay pub)
    (hdimR : ∀ wt r c v,
      ClaimShapeEq pk (algOf wt r) (lay c v) ∧ SameDimsK pk (algOf wt r) (lay c v))
    (hdimD : ∀ c v, ClaimShapeEq pk dummy (lay c v) ∧ SameDimsK pk dummy (lay c v))
    (hfl : LayoutFreshK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub nF H L B
      (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS))
    (hag : FreshAgreeK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub M H₁ H₂)
    (hhid : HiddenUnhitK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub M H₁ H₂ Q2 (hiddenLoss Q2 Mlog U))
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG)
    (hP : ProverUnpredictable (relK C claimsOf pk εL) (wholeProveK C pk fuel algOf nF H L)
      (unpredLossK LSu NNu nT))
    (hS : SimUnpredictable (relK C claimsOf pk εL)
      (wholeProofSimK C rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)
      (unpredLossK LSu NNu nT))
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (relK C claimsOf pk εL) (keyedA1 ms A1) A2 (wholeProveK C pk fuel algOf nF H L) -
      simGame (relK C claimsOf pk εL) (keyedA1 ms A1) A2
        (wholeProofSimK C rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)| ≤
      memoZkLoss pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS Q1 Q2 Mlog U hfix kOpen
        Mz MS MP C1 LSu NNu nT εL δBG := by
  have hbad := wholeBadBound_memo (nF := nF) (H := H) (L := L) oR pk fuel dummy toC toAlg
    (FriGoodAtM C rd dec rs Q Pq sc)
    hgood Mz MS MP C1 Qc hfuel htoAlg (fun cl σ => qb_hidingSingleProofO hdlD (saltsOf σ) cl fuel)
    hBD hM hMS hMP hshD hround hQc
  have hδBG : 0 ≤ δBG := by
    have := hBG #[] (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)
    simpa only [avg_const, zero_add] using this
  have hε0 := epsMemo_nonneg pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS
  have hb0 : 0 ≤ ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
      lawLoss fuel kOpen Mz MS MP C1 := by
    have h1 : 0 ≤ ByteZk.algBad kOpen := by unfold ByteZk.algBad; positivity
    have h2 : (0 : ℝ) ≤ 2 / (Goldilocks.order : ℝ) ^ 3 := by positivity
    have := lawLoss_nonneg fuel kOpen Mz MS MP C1
    linarith
  have hh0 := hiddenLoss_nonneg Q2 Mlog U
  exact nizk_hidingSingleMemo_shape C hC hR rd hread claimsOf εL pk fuel algOf dummy toC dec rs
    cw Q Pq sc er lay pub M H₁ H₂ ms hdl hdlD hB hfuel hH hL hnR hms hmsD hreal hlay hdimR hdimD
    hfl hag hhid hbad hBG hP hS (by linarith) (unpredLossK_nonneg _ _ _)
    (unpredLossK_nonneg _ _ _) hh A1 A2 hA1 hA2

end Loss

end CertiFri.Zk.WholeProof
