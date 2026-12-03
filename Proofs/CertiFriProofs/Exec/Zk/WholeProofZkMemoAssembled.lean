import CertiFriProofs.Exec.Zk.WholeProofZkMemoLayOpens
import CertiFriProofs.Exec.Zk.WholeProofZkMemoUnpred
import CertiFriProofs.Exec.Zk.WholeProofZkMemoBG

/-!
# Whole-proof zero knowledge with the layout opening, the stage-2 law and the non-transcript
unpredictability discharged

`nizk_hidingSingleMemo_assembled`: `nizk_hidingSingleMemo_shape` with the canonical
`pub c v = algPartAt pk (lay c v) c`, for which

* `LayOpensK` holds for every layout (`layOpensK_algPartAt`);
* `AlgRealizesRunK` follows from the oracle-free `LayReproduces` (`algRealizesRunK_of_reproduces`);
* `StreamBGLaw` holds at `deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD)`
  (`streamBGLaw_of_dims`);
* `ProverUnpredictable` holds at `max (epsMemoAt 1 …) δT` from the bound `δT` at the transcript
  keys (`proverUnpredictable_of_nonT`).
-/

namespace CertiFri.Zk.WholeProof

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Oracle.Program CertiFri.P3
open CertiFri.P3.ByteOracle
open CertiFri.Zk.HidingProver
open CertiFri.Zk.HidingHeights CertiFri.Zk.HidingHeightsMask
open CertiFri.Merkle (Matrix dimsOf)
open Polynomial

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

theorem epsMemoAt_nonneg (m q fuel h LS NN hF LSF NNF nR TS : ℕ) :
    0 ≤ epsMemoAt m q fuel h LS NN hF LSF NNF nR TS :=
  add_nonneg (epsStark_nonneg _ _ _ _) (epsFri_nonneg _ _ _ _ _ _ _ _ _)

open Classical in
/-- **Zero knowledge of the whole hiding single proof, assembled.** -/
theorem nizk_hidingSingleMemo_assembled (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (hC : HShapeOk C) (hR : 0 < R) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (hread : ReadsOnly C rd) (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ)
    (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C WR → HidingAlg)
    (dummy : HidingAlg) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (M : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt16)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF : ℕ} {εl εh εbad δT δS : ℝ}
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hB : memoQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hBD : proverQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hrep : ∀ st wt, relK C claimsOf pk εL st wt →
      LayReproduces C pk algOf toC dec (friV rs cw Q Pq sc er) lay wt)
    (hdimR : ∀ wt r c v,
      ClaimShapeEq pk (algOf wt r) (lay c v) ∧ SameDimsK pk (algOf wt r) (lay c v))
    (hdimD : ∀ c v, ClaimShapeEq pk dummy (lay c v) ∧ SameDimsK pk dummy (lay c v))
    (hfl : LayoutFreshK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay (fun c v => algPartAt pk (lay c v) c) nF H L B εl)
    (hag : FreshAgreeK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay (fun c v => algPartAt pk (lay c v) c) M H₁ H₂)
    (hhid : HiddenUnhitK (relK C claimsOf pk εL) C pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay (fun c v => algPartAt pk (lay c v) c) M H₁ H₂ Q2 εh)
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAtM C rd dec rs Q Pq sc) nF H L B εbad)
    (hT : ProverUnpredictableT C (relK C claimsOf pk εL) (wholeProveK C pk fuel algOf nF H L)
      δT)
    (hS : SimUnpredictable (relK C claimsOf pk εL)
      (wholeProofSimK C rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B) δS)
    (hε : 0 ≤ (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
      epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS + εl + εh) +
        (εbad + (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD)))))
    (hδS : 0 ≤ δS)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (relK C claimsOf pk εL) (keyedA1 ms A1) A2 (wholeProveK C pk fuel algOf nF H L) -
      simGame (relK C claimsOf pk εL) (keyedA1 ms A1) A2
        (wholeProofSimK C rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)| ≤
      ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
          epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS + εl + εh) +
        (εbad + (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD))))) +
        (treeQ hfix + Q1 : ℕ) *
          (max (epsMemoAt 1 pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS) δT + δS) :=
  nizk_hidingSingleMemo_shape C hC hR rd hread claimsOf εL pk fuel algOf dummy toC dec rs cw Q
    Pq sc er lay (fun c v => algPartAt pk (lay c v) c) M H₁ H₂ ms hdl hdlD hB hfuel hH hL hnR
    hms hmsD
    (fun st wt hRel => algRealizesRunK_of_reproduces C pk fuel algOf st toC dec _ lay wt
      (hrep st wt hRel))
    (fun st => layOpensK_algPartAt C pk fuel st toC dec lay) hdimR hdimD hfl hag hhid hbad
    (streamBGLaw_of_dims pk fuel dummy hdlD hBD)
    (proverUnpredictable_of_nonT C claimsOf εL pk fuel algOf hfuel hH hL hms hnR hT) hS hε
    ((epsMemoAt_nonneg _ _ _ _ _ _ _ _ _ _ _).trans (le_max_left _ _)) hδS hh A1 A2 hA1 hA2

end CertiFri.Zk.WholeProof
