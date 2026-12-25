import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoLayOpens
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoBG
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoKeys
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkLayoutFresh
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoPerRecordAgree

/-!
# Zero knowledge of the whole hiding single proof

The view is the whole byte string `Wire.encodeZkSingle p` of the single proof `p`: commitments,
Merkle paths, salts, FRI layers, final polynomial, query answers and proof-of-work witnesses.
Every keyed BLAKE3 evaluation is a query of the byte oracle `ByteAns`.

## The game

`keyedA1 ms A1`: key generation keeping the node table of the fixed tree (`keygenTableOf ms`),
then the adversary's first phase on the generated root; the statement is the claims with the
table. The real and simulated games are `realGame`, `simGame` of `Oracle.Program` at this first
phase, so the prover and the simulator run from key generation's log extended by the adversary's
queries.

## The prover, the simulator, the relation

* `wholeProve` (`WholeProofHybrid.lean`): the memoized prover `hidingSingleProveMOWith`, which
  computes every value once and reads the fixed tree from the key's node table; it equals the
  honest single proof on every oracle agreeing with key generation
  (`progRun_hidingSingleProveMOWith_keyed`). Its witness `WitBG` holds the traces and
  accumulators at every pair of stage-2 challenges `(β, γ)`.
* `wholeProofSim`: the per-mask simulator with a circuit per challenge record. It takes the
  statement `(cl, fx)`, the public maps `dummy`, `toC`, `dec`, `V`, `lay`, the mask reading
  `rd`, a per-mask core sample `HCoreM rd (dec x)` per record, the salt table and `B` digests,
  and never the witness. The record `toC cl c` reads the claims, whose lookup sum enters the
  numerator of the first circuit.
* `wholeRel`: the claims, a table covering the fixed tree, and a witness honest, for the circuit
  `circOf C₀ NumOf (toC cl c)` of the record, at all but a fraction `εL` of the pairs `(β, γ)`.
* **Algebraic step.** The per-mask theorem `hiding_hvzk_heights_mask` at each record, with the
  shipped reading `rdAdj`, whose count `maskCountP_of_check_shape` follows from `ZkKey.check`
  and the accepted shape for any number of heights.

## The theorems

* `hvzkRom_hidingSingle`: HVZK of `wholeProve` against `wholeProofSim` from the named parts of
  the layout hybrid, the bad-record bound and the law of `(β, γ)`.
* `nizk_hidingSingle_parts`: zero knowledge from the named parts:
  `|realGame − simGame| ≤ (εr + εd + εl + εh) + (εbad + (εL + δBG)) + (treeQ hfix + Q1)(δP + δS)`,
  `Q1`, `Q2` the query bounds of the two adversary phases (`Q2` enters through `εh`), `treeQ hfix`
  the queries of key generation.
* `nizk_hidingSingle`: the query bound, the real and dummy freshness (`εr = εd = epsMemo …`), the
  layout opening (canonical `pub cl c v = algPartAt pk (lay cl c v) c`, `layOpensP_algPartAt`;
  `AlgRealizesRun` from the oracle-free `LayReproducesP`), the law of `(β, γ)`
  (`streamBGLaw_of_dims`), the bad-record bound (`wholeBadBound_memo`) and both unpredictability
  bounds (`CodeKeysFrom`) discharged. The remaining hypotheses are shape conditions, the
  interface of the concrete maps (`LayReproducesP`, `ClaimShapeEq`, `SameDimsK`, `ReadsOnly`,
  `HShapeOk`), the deterministic key origin `CodeKeysFrom`, and the layout-hybrid residuals
  `LayoutFresh`, `FreshAgree`, `HiddenUnhit`.
* `nizk_hidingSingle_disch`: `nizk_hidingSingle` with the key origin (`codeKeysFrom_memo`,
  `|Wset| ≤ 2`), the layout freshness (`layoutFresh_wholeRel`) and the agreement of fresh runs
  (`freshAgree_holds`, at `agreeLogP`, `hidP₁`, `hidP₂`) discharged; `HiddenUnhit` remains.
* `nizk_hidingSingle_preset`: `nizk_hidingSingle` at a key whose FRI parameters are one of
  `hidingPresets`.

## History

An earlier statement of this theorem used the unmemoized prover `hidingSingleProve` with a single
circuit, the plain simulator and a hybrid step `SaltedFsComposition`. Three of its hypotheses are
false for the model: the unmemoized prover repeats queries, so its programmed runs are never fresh
(`not_progFresh_hidingSingleProofO`); every run of it opens the public fixed tree and logs one of
its leaf keys, so the unpredictability bounds fail with preprocessed traces; and one circuit for
all records cannot describe numerators that read `α`, `β`, `γ` and the claims.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## The layout obligations with the canonical `pub` -/

section Layout

variable {n w S P R WR : ℕ} {Cf : Type} {β : Type}
variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- **The layout reproduces the honest algebraic part** (oracle-free): at the claims `cl`, every
challenge `c` and randomness `r`, the honest algebraic part and the layout of its view at `c`
have the same algebraic part at `c`. -/
def LayReproducesP (pk : ProvingKey) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (cl : ByteZk.Claims) (wt : WitBG n w P) : Prop :=
  ∀ (c : RunChal) (r : Rand C₀ WR),
    algPartAt pk (algOf wt r) c =
      algPartAt pk (lay cl c (viewAtP C₀ NumOf toC dec V cl wt c r)) c

theorem layOpensP_algPartAt (pk : ProvingKey) (fuel : ℕ) (s : KStmt)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg) :
    LayOpens C₀ NumOf pk fuel s toC dec lay (fun cl c v => algPartAt pk (lay cl c v) c) :=
  fun c v G salts h => by rw [algPartOf_proofK, h]

theorem algRealizesRunP_of_reproduces (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (s : KStmt)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (wt : WitBG n w P) (h : LayReproducesP C₀ NumOf pk algOf toC dec V lay s.1 wt) :
    AlgRealizesRun C₀ NumOf pk fuel algOf s toC dec V
      (fun cl c v => algPartAt pk (lay cl c v) c) wt :=
  fun r G salts => by
    rw [algPartOf_proofK]
    exact h _ r

theorem layReproducesP_const (pk : ProvingKey) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β) (a : HidingAlg)
    (cl : ByteZk.Claims) (wt : WitBG n w P) :
    LayReproducesP C₀ NumOf pk (fun _ _ => a) toC dec V (fun _ _ _ => a) cl wt :=
  fun _ _ => rfl

end Layout

/-! ## The theorem -/

section Main

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

/-- **HVZK of the whole prover against the simulator**, from the named parts. -/
theorem hvzkRom_hidingSingle (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    {N Q2 : ℕ} {εr εd εl εh εbad δBG : ℝ}
    (hq : ∀ st wt ρ, (wholeProve C₀ pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hreal : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt →
      AlgRealizesRun C₀ NumOf pk fuel algOf st toC dec (friV rs cw Q Pq sc er) pub wt)
    (hlay : ∀ st, LayOpens C₀ NumOf pk fuel st toC dec lay pub)
    (hdimR : ∀ wt r cl c v,
      ClaimShapeEq pk (algOf wt r) (lay cl c v) ∧ SameDimsK pk (algOf wt r) (lay cl c v))
    (hdimD : ∀ cl c v, ClaimShapeEq pk dummy (lay cl c v) ∧ SameDimsK pk dummy (lay cl c v))
    (hfr : RealFresh (wholeRel C₀ NumOf claimsOf pk toC εL) C₀ pk fuel algOf nF H L B εr)
    (hfd : DummyFresh (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel dummy nF H L B εd)
    (hfl : LayoutFresh C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay pub nF H L B εl)
    (hag : FreshAgree C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay pub M H₁ H₂)
    (hhid : HiddenUnhit C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay pub M H₁ H₂ Q2 εh)
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAt C₀ NumOf rd dec rs Q Pq sc) nF H L B
      εbad)
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG) :
    HvzkRom (wholeRel C₀ NumOf claimsOf pk toC εL) (wholeProve C₀ pk fuel algOf nF H L)
      (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)
      Q2 ((εr + εd + εl + εh) + (εbad + (εL + δBG))) := by
  intro st wt hRel D hD
  have hprem : CompPremises C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy
      toC dec (friV rs cw Q Pq sc er) lay pub st wt :=
    ⟨hRel, hreal st wt hRel, hlay st, fun r => hdimR wt r st.1, hdimD st.1⟩
  have hhyb := layHybridClose_of_parts C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel
    algOf dummy toC dec (friV rs cw Q Pq sc er) lay pub M H₁ H₂ hfr hfd hfl hag hhid
  refine (hvzk_of_layHybrid C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) hC hR rd hread pk
    fuel algOf dummy toC dec rs cw Q Pq sc er lay pub hq hNB hhyb st wt hprem D hD).trans ?_
  exact add_le_add le_rfl
    (avg_badAtP_le C₀ NumOf claimsOf pk fuel dummy rd toC dec rs Q Pq sc hbad hBG st wt hRel)

open Classical in
/-- **Zero knowledge of the whole hiding single proof**, from the named parts. -/
theorem nizk_hidingSingle_parts (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {N Q1 Q2 hfix : ℕ}
    {εr εd εl εh εbad δBG δP δS : ℝ}
    (hq : ∀ st wt ρ, (wholeProve C₀ pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hreal : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt →
      AlgRealizesRun C₀ NumOf pk fuel algOf st toC dec (friV rs cw Q Pq sc er) pub wt)
    (hlay : ∀ st, LayOpens C₀ NumOf pk fuel st toC dec lay pub)
    (hdimR : ∀ wt r cl c v,
      ClaimShapeEq pk (algOf wt r) (lay cl c v) ∧ SameDimsK pk (algOf wt r) (lay cl c v))
    (hdimD : ∀ cl c v, ClaimShapeEq pk dummy (lay cl c v) ∧ SameDimsK pk dummy (lay cl c v))
    (hfr : RealFresh (wholeRel C₀ NumOf claimsOf pk toC εL) C₀ pk fuel algOf nF H L B εr)
    (hfd : DummyFresh (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel dummy nF H L B εd)
    (hfl : LayoutFresh C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay pub nF H L B εl)
    (hag : FreshAgree C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay pub M H₁ H₂)
    (hhid : HiddenUnhit C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay pub M H₁ H₂ Q2 εh)
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAt C₀ NumOf rd dec rs Q Pq sc) nF H L B
      εbad)
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG)
    (hP : ProverUnpredictable (wholeRel C₀ NumOf claimsOf pk toC εL)
      (wholeProve C₀ pk fuel algOf nF H L) δP)
    (hS : SimUnpredictable (wholeRel C₀ NumOf claimsOf pk toC εL)
      (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B) δS)
    (hε : 0 ≤ (εr + εd + εl + εh) + (εbad + (εL + δBG))) (hδP : 0 ≤ δP) (hδS : 0 ≤ δS)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProve C₀ pk fuel algOf nF H L) -
      simGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)|
      ≤ ((εr + εd + εl + εh) + (εbad + (εL + δBG))) + (treeQ hfix + Q1 : ℕ) * (δP + δS) :=
  nizk_of_hvzkRom _ (keyedA1 ms A1) A2 _ _ (qb_keyedA1 ms A1 hh hA1) hA2
    (hvzkRom_hidingSingle C₀ NumOf hC hR rd hread claimsOf εL pk fuel algOf dummy toC dec
      rs cw Q Pq sc er lay pub M H₁ H₂ hq hNB hreal hlay hdimR hdimD hfr hfd hfl hag hhid hbad
      hBG)
    hP hS hε hδP hδS

open Classical in
/-- **Zero knowledge of the whole hiding single proof.** Against an adversary whose first phase,
run after key generation (`keyedA1`), makes at most `Q1` queries and whose second at most `Q2`,
the real game of the memoized prover `wholeProve` and the simulated game of `wholeProofSim`,
which sees the statement `(claims, table)` and never the witness, differ by at most the bound
below. The query bound, the real and dummy freshness, the layout opening (canonical `pub`), the
law of `(β, γ)`, the bad-record bound and both unpredictability bounds are discharged; the
remaining hypotheses are shape conditions, the interface of the concrete maps
(`LayReproducesP`, `ClaimShapeEq`, `SameDimsK`, `ReadsOnly`, `HShapeOk`), the deterministic key
origin `CodeKeysFrom`, and the layout-hybrid residuals `LayoutFresh`, `FreshAgree`,
`HiddenUnhit`. -/
theorem nizk_hidingSingle (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) {εL : ℝ} (hεL : 0 ≤ εL) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF wd : ℕ} {εl εh : ℝ} (hεl : 0 ≤ εl) (hεh : 0 ≤ εh)
    {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Mz MS MP C1 Qc : ℕ)
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hdlL : ∀ cl c v, DimsLe pk (lay cl c v) hD nR TS)
    (hB : memoQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hBD : proverQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) →
      FriGoodAt C₀ NumOf rd dec rs Q Pq sc x)
    (htoAlg : ∀ cl c, toAlg (toC cl c) = algSampleRC kOpen c)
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
    (hrep : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt →
      LayReproducesP C₀ NumOf pk algOf toC dec (friV rs cw Q Pq sc er) lay st.1 wt)
    (hdimR : ∀ wt r cl c v,
      ClaimShapeEq pk (algOf wt r) (lay cl c v) ∧ SameDimsK pk (algOf wt r) (lay cl c v))
    (hdimD : ∀ cl c v, ClaimShapeEq pk dummy (lay cl c v) ∧ SameDimsK pk dummy (lay cl c v))
    (hfl : LayoutFresh C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) nF H L B εl)
    (hag : FreshAgree C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) M H₁ H₂)
    (hhid : HiddenUnhit C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) M H₁ H₂ Q2
      εh)
    {W : KStmt → DomainSep.KeyedInput → Finset Digest} {Ok : HidingAlg → Prop}
    (hK : CodeKeysFrom pk fuel W Ok nF H L) (hok : ∀ wt r, Ok (algOf wt r))
    (hokL : ∀ cl c v, Ok (lay cl c v)) (hw : ∀ st x, (W st x).card ≤ wd)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProve C₀ pk fuel algOf nF H L) -
      simGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)|
      ≤ ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS + εl + εh) +
          ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
              lawLoss fuel kOpen Mz MS MP C1) +
            (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD))))) +
        (treeQ hfix + Q1 : ℕ) *
          ((memoQ pk.pub.sys.fri.numQueries fuel hD nR TS * ((wd : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) +
            (B * ((wd : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)))) := by
  have hq : ∀ st wt ρ, (wholeProve C₀ pk fuel algOf nF H L st wt ρ).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st wt ρ =>
    qb_hidingSingleProveMOWith (hdl wt ρ.1) (saltsOf ρ.2) st.1 fuel st.2
  have hqD : ∀ st (σ : SaltRnd nF H L), (codeK pk fuel st dummy (saltsOf σ)).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st σ =>
    qb_hidingSingleProveMOWith hdlD (saltsOf σ) st.1 fuel st.2
  have hqL : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound
        (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st c v σ =>
    qb_hidingSingleProveMOWith (hdlL st.1 c v) (saltsOf σ) st.1 fuel st.2
  have hcov : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt →
      Cover (saltedMats pk.fixed pk.fixedSalt) st.2 := fun _ _ h => h.2.1
  have hbad := wholeBadBound_memo (nF := nF) (H := H) (L := L) oR pk fuel dummy toC toAlg
    (FriGoodAt C₀ NumOf rd dec rs Q Pq sc) hgood Mz MS MP C1 Qc hfuel htoAlg
    (fun cl σ => qb_hidingSingleProofO hdlD (saltsOf σ) cl fuel) hBD hM hMS hMP hshD hround hQc
  have hε0 := epsMemo_nonneg pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS
  have hb0 : 0 ≤ ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
      lawLoss fuel kOpen Mz MS MP C1 := by
    have h1 : 0 ≤ ByteZk.algBad kOpen := by unfold ByteZk.algBad; positivity
    have h2 : (0 : ℝ) ≤ 2 / (Goldilocks.order : ℝ) ^ 3 := by positivity
    have := lawLoss_nonneg fuel kOpen Mz MS MP C1
    linarith
  have hBG := streamBGLaw_of_dims (nF := nF) (H := H) (L := L) pk fuel dummy hdlD hBD
  have hδBG : 0 ≤ deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD) := by
    have := hBG #[] (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)
    simpa only [avg_const, zero_add] using this
  have hu : ∀ M' : ℕ, (0 : ℝ) ≤ M' * ((wd : ℝ) / Fintype.card Digest) +
      ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) := fun _ => by positivity
  exact nizk_hidingSingle_parts C₀ NumOf hC hR rd hread claimsOf εL pk fuel algOf dummy toC dec
    rs cw Q Pq sc er lay (fun cl c v => algPartAt pk (lay cl c v) c) M H₁ H₂ ms hq hB
    (fun st wt hRel => algRealizesRunP_of_reproduces C₀ NumOf pk fuel algOf st toC dec _ lay wt
      (hrep st wt hRel))
    (fun st => layOpensP_algPartAt C₀ NumOf pk fuel st toC dec lay) hdimR hdimD
    (realFresh_of_shape _ C₀ pk fuel algOf hq hB hfuel hH hL hms hnR hcov)
    (dummyFresh_of_shape _ pk fuel dummy hqD hB hfuel hH hL hmsD hnR hcov)
    hfl hag hhid hbad hBG
    (proverUnpredictable_of_keys C₀ _ pk hcov fuel algOf hK hok hq hw)
    (simUnpredictable_of_keys C₀ NumOf rd _ pk hcov fuel dummy toC dec _ lay hK hokL hqL hB hw)
    (by linarith) (hu _) (hu _) hh A1 A2 hA1 hA2

open Classical in
/-- **Zero knowledge of the whole hiding single proof, with the key origin, the layout freshness
and the agreement of fresh runs discharged.** The keys of the memoized code carry an answer in a
set of at most two digests or a salt of the table (`codeKeysFrom_memo`); the layout run is fresh
outside collisions of the salt table or the stream and non-canonical answers
(`layoutFresh_wholeRel`); fresh runs agree outside the unopened salted leaves
(`freshAgree_holds`), for layouts whose opened claims and final polynomials are empty exactly when
those of the honest part and of the dummy are (`ObsEmptyEq`). The remaining layout-hybrid
residual is `HiddenUnhit` at `agreeLogP`, `hidP₁`, `hidP₂`. -/
theorem nizk_hidingSingle_disch (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) {εL : ℝ} (hεL : 0 ≤ εL) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF : ℕ} {εh : ℝ} (hεh : 0 ≤ εh)
    {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Mz MS MP C1 Qc : ℕ)
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hdlL : ∀ cl c v, DimsLe pk (lay cl c v) hD nR TS)
    (hB : memoQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hBD : proverQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hmsL : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) →
      FriGoodAt C₀ NumOf rd dec rs Q Pq sc x)
    (htoAlg : ∀ cl c, toAlg (toC cl c) = algSampleRC kOpen c)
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
    (hrep : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt →
      LayReproducesP C₀ NumOf pk algOf toC dec (friV rs cw Q Pq sc er) lay st.1 wt)
    (hdimR : ∀ wt r cl c v,
      ClaimShapeEq pk (algOf wt r) (lay cl c v) ∧ SameDimsK pk (algOf wt r) (lay cl c v))
    (hdimD : ∀ cl c v, ClaimShapeEq pk dummy (lay cl c v) ∧ SameDimsK pk dummy (lay cl c v))
    (hobsR : ∀ wt r cl c v, ObsEmptyEq pk (algOf wt r) (lay cl c v))
    (hobsD : ∀ cl c v, ObsEmptyEq pk dummy (lay cl c v))
    (hhid : HiddenUnhit C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c)
      (agreeLogP (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf pk fuel algOf dummy toC dec
        (friV rs cw Q Pq sc er) lay)
      (hidP₁ (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf pk fuel algOf dummy toC dec
        (friV rs cw Q Pq sc er) lay)
      (hidP₂ (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf pk fuel algOf dummy toC dec
        (friV rs cw Q Pq sc er) lay) Q2 εh)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProve C₀ pk fuel algOf nF H L) -
      simGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)|
      ≤ ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            ((((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) +
              ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
              B * (((1 + (2 ^ 32 - 1) ^ 4 : ℕ) : ℝ) / Fintype.card Digest)) + εh) +
          ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
              lawLoss fuel kOpen Mz MS MP C1) +
            (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD))))) +
        (treeQ hfix + Q1 : ℕ) *
          ((memoQ pk.pub.sys.fri.numQueries fuel hD nR TS *
                (((2 : ℕ) : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) +
            (B * (((2 : ℕ) : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)))) := by
  have hqL : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound
        (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st c v σ =>
    qb_hidingSingleProveMOWith (hdlL st.1 c v) (saltsOf σ) st.1 fuel st.2
  have hfl := layoutFresh_wholeRel C₀ NumOf claimsOf εL pk fuel hfuel algOf dummy toC dec
    (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) hmsL hnR hqL hB
  have hag := freshAgree_holds (nF := nF) (H := H) (L := L) (B := B)
    (wholeRel C₀ NumOf claimsOf pk toC εL) C₀ NumOf pk fuel algOf dummy toC dec
    (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c)
    fun s wt _ => ⟨fun r c v => hobsR wt r s.1 c v, fun c v => hobsD s.1 c v⟩
  have hεl : (0 : ℝ) ≤ (((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) *
      (1 / (Fintype.card Wire.Salt : ℝ)) + ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
      B * (((1 + (2 ^ 32 - 1) ^ 4 : ℕ) : ℝ) / Fintype.card Digest) := by positivity
  exact nizk_hidingSingle C₀ NumOf hC hR rd hread claimsOf hεL pk fuel algOf dummy toC dec rs cw
    Q Pq sc er lay _ _ _ ms hεl hεh oR toAlg Mz MS MP C1 Qc hdl hdlD hdlL hB hBD hfuel hH hL hnR
    hms hmsD hgood htoAlg hM hMS hMP hshD hround hQc hrep hdimR hdimD hfl hag hhid
    (codeKeysFrom_memo pk fuel hnR) hms hmsL (fun _ x => card_Wset_le _ x) hh A1 A2 hA1 hA2

end Main

/-! ## The shipped hiding presets -/

section Presets

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

open Classical in
/-- **Zero knowledge of the whole single proof at a shipped hiding preset**: `nizk_hidingSingle`
for a key whose FRI parameters are one of `hidingPresets` (`ultraCompact400KBZk`,
`compact400KBBalanced`, `compact400KBFast`). The loss depends on the preset only through the
counts of the shape conditions. -/
theorem nizk_hidingSingle_preset (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) {εL : ℝ} (hεL : 0 ≤ εL) (pk : ProvingKey)
    (_hfri : pk.pub.sys.fri ∈ hidingPresets)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF wd : ℕ} {εl εh : ℝ} (hεl : 0 ≤ εl) (hεh : 0 ≤ εh)
    {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Mz MS MP C1 Qc : ℕ)
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hdlL : ∀ cl c v, DimsLe pk (lay cl c v) hD nR TS)
    (hB : memoQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hBD : proverQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) →
      FriGoodAt C₀ NumOf rd dec rs Q Pq sc x)
    (htoAlg : ∀ cl c, toAlg (toC cl c) = algSampleRC kOpen c)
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
    (hrep : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt →
      LayReproducesP C₀ NumOf pk algOf toC dec (friV rs cw Q Pq sc er) lay st.1 wt)
    (hdimR : ∀ wt r cl c v,
      ClaimShapeEq pk (algOf wt r) (lay cl c v) ∧ SameDimsK pk (algOf wt r) (lay cl c v))
    (hdimD : ∀ cl c v, ClaimShapeEq pk dummy (lay cl c v) ∧ SameDimsK pk dummy (lay cl c v))
    (hfl : LayoutFresh C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) nF H L B εl)
    (hag : FreshAgree C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) M H₁ H₂)
    (hhid : HiddenUnhit C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) M H₁ H₂ Q2
      εh)
    {W : KStmt → DomainSep.KeyedInput → Finset Digest} {Ok : HidingAlg → Prop}
    (hK : CodeKeysFrom pk fuel W Ok nF H L) (hok : ∀ wt r, Ok (algOf wt r))
    (hokL : ∀ cl c v, Ok (lay cl c v)) (hw : ∀ st x, (W st x).card ≤ wd)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProve C₀ pk fuel algOf nF H L) -
      simGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)|
      ≤ ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS + εl + εh) +
          ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
              lawLoss fuel kOpen Mz MS MP C1) +
            (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD))))) +
        (treeQ hfix + Q1 : ℕ) *
          ((memoQ pk.pub.sys.fri.numQueries fuel hD nR TS * ((wd : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) +
            (B * ((wd : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)))) :=
  nizk_hidingSingle C₀ NumOf hC hR rd hread claimsOf hεL pk fuel algOf dummy toC dec rs cw Q Pq
    sc er lay M H₁ H₂ ms hεl hεh oR toAlg Mz MS MP C1 Qc hdl hdlD hdlL hB hBD hfuel hH hL hnR
    hms hmsD hgood htoAlg hM hMS hMP hshD hround hQc hrep hdimR hdimD hfl hag hhid hK hok hokL
    hw hh A1 A2 hA1 hA2

end Presets

end Cryptix.CertiFRI.Zk.WholeProof
