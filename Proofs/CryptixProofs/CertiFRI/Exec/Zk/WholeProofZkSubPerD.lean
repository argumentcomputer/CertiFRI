import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkLocalPerD

/-!
# Whole-proof zero knowledge for a sub-relation at the tightened loss, per-circuit widths

`nizk_hidingSingle_subD` of `WholeProofZkSubD.lean` for the model `HCircuitPer`: the layout
freshness at `epsLayD` (`layoutFresh_memoD`) and the query counts `memoQD`, `proverQD`.
-/
namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Zk.HidingHeights hiding accs assemble colCore cols colView coreAcc coreCols coreHyb
  coreHyb_uniform coreMask corePre corePre_coreHyb coreSlices coreSlices_coreHyb FriRest HChal
  HCore HGood HHonest HRand HShapeOk HView hyb1 hyb1_eq_hyb2 hyb2 hyb2_eq_assemble lift1
  lift1_agree lift1_spec lift2 lift2_agree lift2_spec maskAcc_uniform maskCore mask_eval_uniform
  masks maskView mem_MPts_c mem_MPts_lm mem_ptSetL_gx mem_ptSetL_x MPts natDegree_realW_lt
  natDegree_simW_lt natDegree_witW_lt Opn pow_ne_one_of_mem_ptSetL Pre ptSetL ptView quot
  quot_mul_den Rand real_eq_hyb1 realPre realView realW roll_agree rollDeg rollPts simFri simW
  slices sliceView tailCore top_residue tvCol_uniform UVec witW xAcc xCols xMasks XRand xSlices zg
open Cryptix.CertiFRI.Zk.HidingHeightsMask hiding assembleM coreAccM coreColsM coreHybM coreHyb_uniformM
  coreMaskAt coreMaskM corePre_coreHybM corePreM coreSlices_coreHybM coreSlicesM HCoreM HGoodM
  hyb1_eq_hyb2M hyb2_eq_assembleM lift1_agreeM lift2_agreeM maskAcc_uniformM maskCoreM
  mask_eval_uniformM mem_MPtsP_c mem_MPtsP_lm MPtsP MPtsP_subset numAtM_coreMaskAt
  pow_ne_one_of_mem_ptSetLM ReadsOnly real_eq_hyb1M roll_agreeM top_residueM tvCol_uniformM
open Cryptix.CertiFRI.Zk.HidingHeightsPer Cryptix.CertiFRI.Zk.HidingHeightsPerMask

section Main

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

open Classical in
/-- **Zero knowledge of the whole hiding single proof for a relation `Rel ⊆ wholeRel`** at the
tightened loss: `nizk_hidingSingle_sub` with the layout freshness at `epsLayD` and the query
counts `memoQD`, `proverQD`, `cb` the commit-round proof-of-work bits of the key. -/
theorem nizk_hidingSingle_subD (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) {εL : ℝ} (hεL : 0 ≤ εL) (pk : ProvingKey)
    (Rel : KStmt → WitBG n w P → Prop)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (hsub : ∀ s wt, Rel s wt → wholeRel C₀ NumOf claimsOf pk toC εL s wt)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF : ℕ}
    {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Mz MS MP C1 Qc : ℕ)
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hdlL : ∀ cl c v, DimsLe pk (lay cl c v) hD nR TS)
    (hB : memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD nR TS ≤ B)
    (hBD : proverQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hmsL : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS)
    (hgoodS : ∀ (cl : ByteZk.Claims) (σ : SaltRnd nF H L) (ω : Fin B → Digest),
      ¬ (DecodeZk.AlgBad oR (toAlg (toC cl (streamChal pk fuel dummy cl σ ω))) ∨
        DecodeZk.BetaBad (toAlg (toC cl (streamChal pk fuel dummy cl σ ω)))) →
      FriGoodAt C₀ NumOf rd dec rs Q Pq sc (toC cl (streamChal pk fuel dummy cl σ ω)))
    {u : Fp3Model} (hu : u ≠ 0)
    (htoAlg : ∀ cl c, toAlg (toC cl c) = scaleβ u (algSampleRC kOpen c))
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
    (hrep : ∀ st wt, Rel st wt →
      LayReproducesP C₀ NumOf pk algOf toC dec (friV rs cw Q Pq sc er) lay st.1 wt)
    (hdimR : ∀ wt r cl c v,
      ClaimShapeEq pk (algOf wt r) (lay cl c v) ∧ SameDimsK pk (algOf wt r) (lay cl c v))
    (hdimD : ∀ cl c v, ClaimShapeEq pk dummy (lay cl c v) ∧ SameDimsK pk dummy (lay cl c v))
    (hobsR : ∀ wt r cl c v, ObsEmptyEq pk (algOf wt r) (lay cl c v))
    (hobsD : ∀ cl c v, ObsEmptyEq pk dummy (lay cl c v))
    (hgen : ∀ st wt, Rel st wt → ∀ r c,
      GenOk pk (algOf wt r)
        (lay st.1 c (viewAtP C₀ NumOf toC dec (friV rs cw Q Pq sc er) st.1 wt c r)) c
        ((algOf wt r).opened c.stark) nF H L)
    (hrows : ∀ st wt, Rel st wt → ∀ r c,
      RoundRowsAgree pk (algOf wt r)
        (lay st.1 c (viewAtP C₀ NumOf toC dec (friV rs cw Q Pq sc er) st.1 wt c r)) c)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame Rel (keyedA1 ms A1) A2 (wholeProve C₀ pk fuel algOf nF H L) -
      simGame Rel (keyedA1 ms A1) A2
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)|
      ≤ ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsLayD nF H L B +
            epsHidD Q2 (memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD
              nR TS) nF H L B
              (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS)) +
          ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
              lawLoss fuel kOpen Mz MS MP C1) +
            (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD))))) +
        (treeQ hfix + Q1 : ℕ) *
          ((memoQD pk.pub.sys.fri.numQueries fuel pk.pub.sys.fri.commitPowBits hD nR TS *
                (((2 : ℕ) : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) +
            (B * (((2 : ℕ) : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)))) := by
  exact (privacyAfter_hidingSingle_subD (Q1 := Q1) (Q2 := Q2) (hfix := hfix)
    C₀ NumOf hC hR rd hread claimsOf hεL pk Rel fuel algOf dummy toC dec hsub rs cw Q Pq sc er
    lay oR toAlg Mz MS MP C1 Qc hdl hdlD hdlL hB hBD hfuel hH hL hnR hms hmsD hmsL hgoodS hu
    htoAlg hM hMS hMP hshD hround hQc hrep hdimR hdimD hobsR hobsD hgen hrows
    ).games (keyedA1 ms A1) A2 (qb_keyedA1 ms A1 hh hA1) hA2

end Main

end Cryptix.CertiFRI.Zk.WholeProofPer
