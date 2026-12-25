import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMain
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkSubPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcretePer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfConcrete2Per

/-!
# Zero knowledge of the hiding single proof at the concrete maps of a key, per-circuit widths

`nizk_hidingSingle_sub` of the per-circuit model instantiated with the concrete maps of the key
`pk`: the circuit `circK pk D` of the key's shape (`HShape.circuitPer`), circuit `c` with its own
`w c` columns and `S c` quotient slices; the numerators `numAtOf D` read at the record, the mask
reading `rdAdj`; the record map `toCRec`, the decoding `decOf`, the view map `viewK` (shared with
the uniform model: it reads the rounds and the rescalings only), the honest engine `algHonest2`,
its layout `algLay2`, the dummy `dummyK`.

The relation is `concreteRel` (`wholeRel` and an honest witness), at the loss `lookupLoss D`. What
remains is `KeyOkPer`, the conditions on the key, the batch `D`, the layout and the bounds (each
circuit's numerators fit its own `S c` slices, `numDeg`), and `HGoodStream`. The loss `zkLoss` is
that of the uniform model, at the tensor size and widths of the per-circuit zeros of the layout.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Zk.HidingHeightsPer hiding accs assemble colCore cols colView coreAcc coreCols coreHyb
  coreHyb_uniform coreMask corePre corePre_coreHyb coreSlices coreSlices_coreHyb FriRest HChal
  HCore HGood HHonest HRand HShapeOk HView hyb1 hyb1_eq_hyb2 hyb2 hyb2_eq_assemble lift1
  lift1_agree lift1_spec lift2 lift2_agree lift2_spec maskAcc_uniform maskCore mask_eval_uniform
  masks maskView mem_MPts_c mem_MPts_lm mem_ptSetL_gx mem_ptSetL_x MPts natDegree_realW_lt
  natDegree_simW_lt natDegree_witW_lt Opn pow_ne_one_of_mem_ptSetL Pre ptSetL ptView quot
  quot_mul_den Rand real_eq_hyb1 realPre realView realW roll_agree rollDeg rollPts simFri simW
  slices sliceView tailCore top_residue tvCol_uniform UVec witW xAcc xCols xMasks XRand xSlices zg
open Cryptix.CertiFRI.Zk.HidingHeightsPerMask hiding assembleM coreAccM coreColsM coreHybM coreHyb_uniformM
  coreMaskAt coreMaskM corePre_coreHybM corePreM coreSlices_coreHybM coreSlicesM HCoreM HGoodM
  hyb1_eq_hyb2M hyb2_eq_assembleM lift1_agreeM lift2_agreeM maskAcc_uniformM maskCoreM
  mask_eval_uniformM mem_MPtsP_c mem_MPtsP_lm MPtsP MPtsP_subset numAtM_coreMaskAt
  pow_ne_one_of_mem_ptSetLM ReadsOnly real_eq_hyb1M roll_agreeM top_residueM tvCol_uniformM
open Cryptix.CertiFRI.Zk.HidingHeightsPer Cryptix.CertiFRI.Zk.HidingHeightsPerMask
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

variable {P WR kOpen mw mo nR : ℕ}

/-- **The circuit of the key**: the key's shape with the numerators of the batch `D` (the
numerators of the circuit of a record are those read at the record). -/
noncomputable abbrev circK (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w) :
    HCircuitPer GoldilocksField Fp3Model 3 (nOf pk) w S P (rOf pk) :=
  (keyShape pk.pub).circuitPer (S := S) (numAtOf (P := P) D 0 0 0 0)

/-- The tensor size of the zeros of the layout. -/
abbrev tsOf (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (cl : (c : Fin (nOf pk)) → ColLayout (w c))
    (pre : StarkChal → Array (Array (Array Ext))) : ℕ :=
  tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)

/-- The claim shape of the zeros of the layout at the reference run. -/
abbrev shapeOf (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (cl : (c : Fin (nOf pk)) → ColLayout (w c))
    (pre : StarkChal → Array (Array (Array Ext))) : ClaimShape :=
  claimShape (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre))

/-- The number of column challenges of the widest matrix. -/
abbrev c1Of (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (cl : (c : Fin (nOf pk)) → ColLayout (w c))
    (pre : StarkChal → Array (Array (Array Ext))) : ℕ :=
  tensorNumChallenges (maxWidth (shapeOf (S := S) (P := P) (WR := WR) pk cl pre))

/-- **The conditions on the key**, the batch `D`, the layout `(pre, L)` and the bounds. -/
structure KeyOkPer (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ} (D : NumDataPer (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk))
    (fuel nF B : ℕ) : Prop where
  /-- Every layer height is between `2` and `32`. -/
  shape : keyShapeOk pk.pub = true
  /-- Every matrix sits at the level of its layer. -/
  levels : levelsOkB pk.pub (keyShape pk.pub) L.lvl = true
  /-- At least two layers. -/
  layers : 0 < rOf pk
  /-- Every circuit has at least one quotient slice. -/
  slices : ∀ c, 1 ≤ S c
  /-- Every circuit but the last publishes a lookup sum. -/
  pubs : P + 1 = nOf pk
  /-- The first domain fits the two-adicity. -/
  logMax : pubLogMaxHeight pk.pub ≤ 32
  /-- The arities of the schedule sum to at most the first domain. -/
  schedSum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub
  /-- Every arity is positive. -/
  arities : ∀ a ∈ pubSchedule pk.pub, 0 < a
  /-- At least one folding round. -/
  rounds : 1 ≤ (pubSchedule pk.pub).length
  /-- At most `nF` folding rounds. -/
  roundsF : (pubSchedule pk.pub).length ≤ nF
  /-- The three input batches are not empty. -/
  deg0 : (pubLogDegrees pk.pub).getD 0 [] ≠ []
  deg1 : (pubLogDegrees pk.pub).getD 1 [] ≠ []
  deg2 : (pubLogDegrees pk.pub).getD 2 [] ≠ []
  /-- The fixed tree fits the first domain. -/
  fixedH : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub
  /-- The grinding fuel is a field element. -/
  fuelLt : fuel < Goldilocks.order
  /-- The opened fixed traces have sizes independent of the challenges. -/
  preFixed : PreFixed pre
  /-- The opening challenges of the layout number `kOpen`. -/
  kOpenEq : tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
    (shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre)) = kOpen
  /-- The widest matrix has at least two column challenges, and there are claims. -/
  width : 2 ≤ c1Of (S := S) (P := P) (WR := WR) pk D.cl pre ∧
    (claimValues (claimsOfRun pk.pub refRun
      (zeroRef (S := S) (P := P) (WR := WR) D.cl pre))).toList ≠ []
  /-- `B` covers the queries of the memoized and plain provers. -/
  memoB : memoQ pk.pub.sys.fri.numQueries fuel (pubLogMaxHeight pk.pub)
    (pubSchedule pk.pub).length (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre) ≤ B
  proverB : proverQ pk.pub.sys.fri.numQueries fuel (pubLogMaxHeight pk.pub)
    (pubSchedule pk.pub).length (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre) ≤ B
  /-- Each circuit of the batch has the log height of its layer. -/
  hk : ∀ c, D.k c = (keyShape pk.pub).logN ((keyShape pk.pub).lay c)
  /-- The zeros and lookups read only plain nodes. -/
  plain : ∀ c, (D.circ c).PlainOk
  /-- The fixed columns have base values on the trace domain. -/
  fixBase : ∀ c j m, ∃ y : GoldilocksField, (D.fixed c j).eval
    (algebraMap GoldilocksField Fp3Model (twoAdicGen (D.k c) ^ m)) =
      algebraMap GoldilocksField Fp3Model y
  /-- The fixed columns have degree below twice the trace height. -/
  fixDeg : ∀ c j, (D.fixed c j).natDegree ≤ 2 * 2 ^ D.k c - 1
  /-- The numerators of circuit `c` fit its `S c` quotient slices. -/
  numDeg : ∀ c, numBoundDeg (2 * 2 ^ D.k c - 1) (2 ^ D.k c - 1)
    (2 * 2 ^ (keyShape pk.pub).logN (keyShape pk.pub).lm - 1) (D.circ c) < (S c + 1) * 2 ^ D.k c
  /-- The lookup columns hold one extension element per lookup group. -/
  wid : ∀ c, lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
    (D.cl c).stage2.length
  /-- The lookup columns are distinct. -/
  nodup : ∀ c, (D.cl c).stage2.Nodup
  /-- The lookup columns are not main columns. -/
  disj : ∀ c, ∀ i ∈ (D.cl c).stage2, i ∉ (D.cl c).main

/-- The dummy of the key. -/
abbrev dummyK (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ} (D : NumDataPer (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (W : AlgWidths) (Dfin : ℕ) : HidingAlg :=
  algDummy pk (nOf pk) S P WR D.cl pre W Dfin

/-- **The good-record condition at the stream run**: at every claims, salts of the table of the
first domain and answers, if the algebraic sample of the record of the stream run on the dummy is
neither `AlgBad` (for the randomizer group `oR`) nor `BetaBad`, the record is good: `HGoodM rdAdj`
of its decoding `decOf` for its circuit, and `FriGood` for the rounds `recRs2`, the query sets
`recQ`, the point sets `Pq` and the rescalings `recSc`. -/
def HGoodStream (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ} (D : NumDataPer (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk))
    (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (fuel nF B : ℕ) (oR : Fin (2 ^ kOpen)) : Prop :=
  ∀ (cl : ByteZk.Claims)
    (σ : SaltRnd nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub))
    (ω : Fin B → Digest),
    ¬ (DecodeZk.AlgBad oR (toAlgK pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          pk cl (streamChal pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) cl σ
            ω))) ∨
      DecodeZk.BetaBad (toAlgK pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          pk cl (streamChal pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) cl σ
            ω)))) →
    FriGoodAt (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D)) MaskFloor.rdAdj
      (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L) (recRs2 pk.pub)
      (recQ pk.pub) Pq (fun _ => recSc pk.pub (rOf pk))
      (toCRec pk cl (streamChal pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) cl
        σ ω))

open Classical in
/-- **Zero knowledge of the hiding single proof at the concrete maps of the key**: under
`KeyOkPer` and `HGoodStream`, against an adversary whose phases make at most `Q1` and `Q2` queries,
the real game of the memoized prover on the shifted honest engine and the simulated game of the
per-mask simulator, for the relation `concreteRel`, differ by at most `zkLoss`. -/
theorem nizk_hidingSingle_concrete (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w)
    (Num₀ : NumFam (nOf pk) w P) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk)) (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (fuel nF B : ℕ)
    (hok : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (oR : Fin (2 ^ kOpen))
    (hgood : HGoodStream (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W Dfin
      Pq fuel nF B oR)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {hfix Q1 Q2 : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG (nOf pk) w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D)) (keyedA1 ms A1) A2
        (wholeProve (circK (S := S) (P := P) pk D) pk fuel
          (algHonest2 (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk
            (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W (recSc pk.pub (rOf pk))
            Dfin claimsOf)
          nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)) -
      simGame (concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D)) (keyedA1 ms A1) A2
        (wholeProofSim (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D)) MaskFloor.rdAdj pk
          fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) (toCRec pk)
          (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L) (viewK pk Pq)
          (algLay2 pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin) nF
          (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) B)|
      ≤ zkLoss (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre)
          (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) kOpen fuel nF B hfix Q1 Q2
          (lookupLoss D) := by
  have hS := hok.slices
  have hsh := keyShape_ok hok.shape
  have hLv : LevelsOk pk.pub (circK (S := S) (P := P) pk D) L :=
    levelsOk_of_check pk.pub (keyShape pk.pub) _ L hok.levels
  have hsub : ∀ s wt, concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D) s wt →
      wholeRel (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D)) claimsOf pk
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk) (lookupLoss D) s wt :=
    fun _ _ h => h.1
  have hsw : 2 ≤ c1Of (S := S) (P := P) (WR := WR) pk D.cl pre ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) D.cl pre))).toList ≠ [] := hok.width
  unfold zkLoss
  exact nizk_hidingSingle_sub (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D))
    (hShapeOk_circuit (keyShape pk.pub) hsh hS _) hok.layers MaskFloor.rdAdj
    (fun x => readsOnly_numOf (keyShape pk.pub) D.circ D.k D.cl D.fixed x.beta x.gamma x.alpha
      x.acc0)
    claimsOf (by unfold lookupLoss; positivity) pk _ fuel _ _ (toCRec pk) _ hsub
    (recRs2 pk.pub) (recCw pk.pub) (recQ pk.pub) Pq (fun _ => recSc pk.pub (rOf pk))
    (erRec2 pk.pub Pq) (algLay2 pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin)
    ms oR (toAlgK pk) (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ)
    (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ + extQ)
    (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ + extQ +
      (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre + kOpen) * extQ +
      treeQ (pubLogMaxHeight pk.pub))
    (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) (treeQ (pubLogMaxHeight pk.pub))
    (fun wt r => dimsLe_honest2 pk _ (numAtOf D) D.cl pre L W _ Dfin claimsOf hok.preFixed
      hok.fixedH wt r)
    (dimsLe_dummy pk D.cl pre W Dfin hok.preFixed hok.fixedH)
    (fun cls c v => dimsLe_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed hok.fixedH cls c v)
    hok.memoB hok.proverB hok.fuelLt (Nat.succ_pos _) (Nat.two_pow_pos _) hok.roundsF
    (fun wt r => memoShape_honest2 pk _ (numAtOf D) D.cl pre L W _ Dfin claimsOf hok.preFixed
      hok.deg0 hok.deg1 hok.deg2 hok.fixedH hsw wt r)
    (memoShape_dummy pk D.cl pre W Dfin hok.preFixed hok.deg0 hok.deg1 hok.deg2 hok.fixedH hsw)
    (fun cls c v => memoShape_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed hok.deg0
      hok.deg1 hok.deg2 hok.fixedH hsw cls c v)
    hgood (recT_ne_zero pk.pub 0) (fun _ _ => rfl)
    (hM_dummy pk D.cl pre W Dfin) le_rfl le_rfl
    (hshD_dummy pk D.cl pre W Dfin hok.preFixed ⟨hsw.1, le_rfl, hok.kOpenEq, hsw.2⟩)
    (hround_dummy pk D.cl pre W Dfin hok.rounds)
    (hQc_dummy pk D.cl pre W Dfin)
    (fun st wt h => by
      rw [← h.1.1]
      exact layReproduces2 pk _ (numAtOf D) D.cl pre L hLv W _ Dfin Pq claimsOf wt
        h.2.mainFixed)
    (fun wt r cls c v => claimShapeEq_honest_lay2 pk _ (numAtOf D) D.cl pre L W _ Dfin claimsOf
      hok.preFixed wt r cls c v)
    (fun cls c v => claimShapeEq_dummy_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed
      cls c v)
    (fun wt r cls c v => obsEmptyEq_honest_lay2 pk _ (numAtOf D) D.cl pre L W _ Dfin claimsOf
      hok.preFixed wt r cls c v)
    (fun cls c v => obsEmptyEq_dummy_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed
      cls c v)
    (fun st wt h r c => genOk_honest_lay2 pk _ (numAtOf D) D.cl pre L W _ Dfin claimsOf
      hok.roundsF hok.fixedH wt r st.1 c _ c _)
    (fun st wt h r c => by
      rw [← h.1.1]
      exact roundRowsAgree_honest_lay2 pk _ (numAtOf D) D.cl pre L W _ Dfin Pq claimsOf wt c r)
    hh A1 A2 hA1 hA2

/-- **An honest witness satisfies `concreteRel`** under `KeyOkPer`, when it publishes the claims
and the table covers the fixed tree: the numerators of every circuit fit its own `S c` slices by
the tight degree bound `numDeg`. -/
theorem concreteRel_of_keyOk (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w) (Num₀ : NumFam (nOf pk) w P)
    (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk)) (fuel nF B : ℕ)
    (hok : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (s : KStmt) (wt : WitBG (nOf pk) w P)
    (hcl : claimsOf wt = s.1) (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2)
    (hw : HonestRowsWit D (accBG s.1) wt) :
    concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (keyShape pk.pub) Num₀
      D claimsOf pk (lookupLoss D) s wt :=
  concreteRel_of_honest (keyShape pk.pub) (keyShape_ok hok.shape) D hok.hk hok.pubs hok.slices
    Num₀ pk claimsOf s wt hcl hcov hw fun b g α =>
      numDegOk_of_tight_per (keyShape pk.pub) D hok.hk hok.fixDeg hok.numDeg b g α _

end Cryptix.CertiFRI.Zk.WholeProofPer
