import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamRoundsLe
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfConcrete3
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLevelW

/-!
# The concrete theorem for the engine with the fixed-trace addition

`nizk_hidingSingle_concreteL3` is `nizk_hidingSingle_concreteL` for the honest engine with the
public addition `algHonest3` and the view map `viewMap3`, the addition being the DEEP quotients of
the fixed traces `fixDeep` (a function of the key and of the record only, `fixDeep_noFri`). The
truncated rounds read the addition through `erRecT3`, the view of the full rounds being
`viewMap3` (`viewMap3_recRsT`).

`friFaithful_concreteL3` is the faithfulness of the same engine to the verifier with fixed traces
(`friFaithful3_of`), at the key's circuit, the opened fixed traces `keyPre2` and the fixed
polynomials of the fixed traces `T`: `KeyOk3` from `keyOk3_of`, `LevelMatch3` from
`levelMatch3_fixDeep`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## The view map with the addition at the truncated rounds -/

section View

variable {kOpen mw mo nR : ℕ} (pk : ProvingKey) (R : ℕ) (sc : Fin R → Fp3Model)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])

/-- **The reading of the truncated rounds with the public addition**: the FRI view of the public
part at the truncated rounds, added to the FRI part, read through `erRecT`. -/
noncomputable def erRecT3
    (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub)) :
    FriPart (recRsT pk.pub R x) (recQ pk.pub x) (Pq x) → FriRead :=
  fun F => erRecT pk.pub R Pq x (F + friMap (recRsT pk.pub R x) (recCw pk.pub x) (recQ pk.pub x)
    (Pq x) sc (addFix (R := R) fx x (0, 0)).1 (addFix (R := R) fx x (0, 0)).2)

/-- **The truncated rounds with the reader `erRecT3` give the view map with the addition.** -/
theorem viewMap3_recRsT (hR : R ≤ (pubSchedule pk.pub).length) :
    viewMap3 (R := R) pk sc Pq fx =
      friV (recRsT pk.pub R) (recCw pk.pub) (recQ pk.pub) Pq (fun _ => sc)
        (erRecT3 pk R sc Pq fx) := by
  funext x G Wf
  have hV := congrFun (congrFun (congrFun (friV_recRsT (q := pk.pub.sys.fri.numQueries)
    pk.pub R Pq sc hR) x) (G + (addFix (R := R) fx x (0, 0)).1))
    (Wf + (addFix (R := R) fx x (0, 0)).2)
  rw [viewMap3_eq]
  simp only [friV, erRecT3] at hV ⊢
  rw [← friMap_add, hV]
  unfold viewMap2 friV addFix
  simp only [zero_add]

end View

/-! ## The concrete theorem -/

variable {w S P WR kOpen mw mo nR : ℕ}

open Classical in
/-- **Zero knowledge of the hiding single proof at the concrete maps of the key, for the engine
with the fixed-trace addition**: `nizk_hidingSingle_concreteL` with `algHonest3` and `viewMap3`
at the public addition `fixDeep` of the fixed polynomials `fp`. -/
theorem nizk_hidingSingle_concreteL3 (pk : ProvingKey) (D : NumData (nOf pk) w)
    (Num₀ : NumFam (nOf pk) w P) (pre : StarkChal → Array (Array (Array Ext)))
    (fp : ℕ → List GoldilocksField[X])
    (L : DecodeZk.Layout (nOf pk) w S P (rOf pk)) (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (fuel nF B : ℕ)
    (hok : KeyOk (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (hlr : layersAtRoundsB pk.pub = true)
    (oR : Fin (2 ^ kOpen))
    (hgood : HGoodStreamT (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W Dfin
      Pq fuel nF B oR)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {hfix Q1 Q2 : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG (nOf pk) w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D)) (keyedA1 ms A1) A2
        (wholeProve (circK (S := S) (P := P) pk D) pk fuel
          (algHonest3 (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk
            (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W (recSc pk.pub (rOf pk))
            Dfin (fixDeep (S := S) (P := P) (WR := WR) pk D.cl pre fp) claimsOf)
          nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)) -
      simGame (concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D)) (keyedA1 ms A1) A2
        (wholeProofSim (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D)) MaskFloor.rdAdj pk
          fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) (toCRec pk)
          (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L)
          (viewMap3 (R := rOf pk) pk (recSc pk.pub (rOf pk)) Pq
            (fixDeep (S := S) (P := P) (WR := WR) pk D.cl pre fp))
          (algLay2 pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin) nF
          (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) B)|
      ≤ zkLoss (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre)
          (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) kOpen fuel nF B hfix Q1 Q2
          (lookupLoss D) := by
  have hle := rOf_le_of_layersAtRounds pk hlr hok.rounds hok.arities
  rw [viewMap3_recRsT pk (rOf pk) (recSc pk.pub (rOf pk)) Pq _ hle]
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
  have hV := viewMap3_recRsT pk (rOf pk) (recSc pk.pub (rOf pk)) Pq
    (fixDeep (S := S) (P := P) (WR := WR) pk D.cl pre fp) hle
  unfold zkLoss
  exact nizk_hidingSingle_sub (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D))
    (hShapeOk_circuit (keyShape pk.pub) hsh hS _) hok.layers MaskFloor.rdAdj
    (fun x => readsOnly_numOf (keyShape pk.pub) D.circ D.k D.cl D.fixed x.beta x.gamma x.alpha
      x.acc0)
    claimsOf (by unfold lookupLoss; positivity) pk _ fuel _ _ (toCRec pk) _ hsub
    (recRsT pk.pub (rOf pk)) (recCw pk.pub) (recQ pk.pub) Pq (fun _ => recSc pk.pub (rOf pk))
    (erRecT3 pk (rOf pk) (recSc pk.pub (rOf pk)) Pq
      (fixDeep (S := S) (P := P) (WR := WR) pk D.cl pre fp))
    (algLay2 pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin)
    ms oR (toAlgK pk) (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ)
    (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ + extQ)
    (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ + extQ +
      (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre + kOpen) * extQ +
      treeQ (pubLogMaxHeight pk.pub))
    (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) (treeQ (pubLogMaxHeight pk.pub))
    (fun wt r => dimsLe_honest3 pk _ (numAtOf D) D.cl pre L W _ Dfin _ claimsOf hok.preFixed
      hok.fixedH wt r)
    (dimsLe_dummy pk D.cl pre W Dfin hok.preFixed hok.fixedH)
    (fun cls c v => dimsLe_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed hok.fixedH cls c v)
    hok.memoB hok.proverB hok.fuelLt (Nat.succ_pos _) (Nat.two_pow_pos _) hok.roundsF
    (fun wt r => memoShape_honest3 pk _ (numAtOf D) D.cl pre L W _ Dfin _ claimsOf hok.preFixed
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
      rw [← hV, ← h.1.1]
      exact layReproduces3 pk _ (numAtOf D) D.cl pre L hLv W _ Dfin Pq _ claimsOf wt
        h.2.mainFixed)
    (fun wt r cls c v => claimShapeEq_honest_lay3 pk _ (numAtOf D) D.cl pre L W _ Dfin _
      claimsOf hok.preFixed wt r cls c v)
    (fun cls c v => claimShapeEq_dummy_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed
      cls c v)
    (fun wt r cls c v => obsEmptyEq_honest_lay3 pk _ (numAtOf D) D.cl pre L W _ Dfin _ claimsOf
      hok.preFixed wt r cls c v)
    (fun cls c v => obsEmptyEq_dummy_lay2 pk _ (numAtOf D) D.cl pre L W Dfin hok.preFixed
      cls c v)
    (fun st wt h r c => genOk_honest_lay3 pk _ (numAtOf D) D.cl pre L W _ Dfin _ claimsOf
      hok.roundsF hok.fixedH wt r st.1 c _ c _)
    (fun st wt h r c => by
      rw [← hV, ← h.1.1]
      exact roundRowsAgree_honest_lay3 pk _ (numAtOf D) D.cl pre L W _ Dfin Pq _ claimsOf wt c
        r)
    hh A1 A2 hA1 hA2

/-! ## The engine of the theorem is faithful to the verifier -/

/-- **The engine with the fixed-trace addition is faithful to the verifier**, at the key's
circuit, the opened fixed traces `keyPre2` and the fixed polynomials `fpOf` of the fixed traces
`T`: `KeyOk3` from the runnable checks `slotsB` and `fixLayB` and the keygen matrices
(`keyOk3_of`); `LevelMatch3` from the layout of the terms (`LayMatch`), main columns that do not
read the lookup challenges, the runnable weight covers and the runnable level checks
(`levelMatch3_fixDeep`). -/
theorem friFaithful_concreteL3 (pk : ProvingKey) (D : NumData (nOf pk) w)
    (T : FixedKeygen.FixedTrace Goldilocks) (fms : List (FixedKeygen.RowsMatrix Goldilocks))
    (L : DecodeZk.Layout (nOf pk) w S P (rOf pk)) (W : AlgWidths) (Dfin : ℕ)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (wt : WitBG (nOf pk) w P)
    (r : Rand (circK (S := S) (P := P) pk D) WR) (c : RunChal)
    (hsh : (keyShape pk.pub).Ok) (hfix : pk.pub.sys.preprocessedCommit.isSome = true)
    (hs : ZkFixedChecks.slotsB pk.pub.sys = true)
    (hfB : ZkFixedChecks.fixLayB pk.pub.sys pk.pub.active pk.pub.logDegrees T fms = true)
    (hms : pk.fixed = fms.map FixedKeygenEq.toMatrix)
    (hmain : MainFixed D.cl wt)
    (hcov : ZkFixedLevels.coverB (· != 3) pk.pub.sys.fri.logBlowup (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub) (refShape (S := S) (P := P) (WR := WR) pk D.cl
        (keyPre2 pk (fvT pk T) (fviT T))) mw mo = true)
    (hfcov : ZkFixedLevels.fixCoverB pk.pub.sys.fri.logBlowup (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub) (refShape (S := S) (P := P) (WR := WR) pk D.cl
        (keyPre2 pk (fvT pk T) (fviT T))) mw mo = true)
    (hlay : ∀ h : Fin (rOf pk + 1), LayMatch (WR := WR) pk (circK (S := S) (P := P) pk D) D.cl
      (keyPre2 pk (fvT pk T) (fviT T)) L mo h)
    (hlr : layersAtRoundsB pk.pub = true)
    (hin : ZkInputLevels.inAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hfl : ZkFixedLevels.fixAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true)
    (hr : 1 ≤ (pubSchedule pk.pub).length) (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) (hnR : (pubSchedule pk.pub).length ≤ nR)
    (hidx : ∀ t < pk.pub.sys.fri.numQueries, c.indices.getD t 0 < 2 ^ pubLogMaxHeight pk.pub)
    (hζ : GoldilocksExt3.toModel c.stark.zeta ∉ (algebraMap GoldilocksField Fp3Model).range)
    (hdeg : (layerOf3 pk (circK (S := S) (P := P) pk D) (numAtOf D) L (recSc pk.pub (rOf pk))
      (fixDeep (S := S) (P := P) (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
        pk D.cl (keyPre2 pk (fvT pk T) (fviT T)) (fpOf pk (fvT pk T) (fviT T))) wt r
      (toCRec pk (claimsOf wt) c) (pubSchedule pk.pub).length).natDegree < Dfin) :
    FriFaithful pk (hon3 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk
      (circK (S := S) (P := P) pk D) (numAtOf D) D.cl
      (keyPre2 pk (fvT pk T) (fviT T)) L W Dfin
      (fixDeep (S := S) (P := P) (WR := WR) pk D.cl (keyPre2 pk (fvT pk T) (fviT T))
        (fpOf pk (fvT pk T) (fviT T))) claimsOf wt r) c :=
  friFaithful3_of pk _ (numAtOf D) D.cl _ L W Dfin _ (fpOf pk (fvT pk T) (fviT T)) claimsOf wt r c
    (keyOk3_of pk D T fms hsh hfix hs hfB hms) hn hsum hpos hnR hidx hζ
    (levelMatch3_fixDeep pk _ (numAtOf D) D.cl _ L _ claimsOf wt r c (keyPre2_fixed pk _ _)
      hmain hcov hfcov hlay hlr hin hfl hr hpos le_rfl)
    hdeg

end Cryptix.CertiFRI.Zk.WholeProof
