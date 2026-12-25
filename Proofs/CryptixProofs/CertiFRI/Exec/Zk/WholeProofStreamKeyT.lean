import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamKey
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamTrunc

/-!
# The concrete theorem with the folding rounds truncated at the last roll-in

`HGoodStreamT` is `HGoodStream` at the truncated rounds `recRsT pk.pub (rOf pk)`, which have
`rOf pk` rounds by construction. It follows from `KeyOk` and `StreamKeyOkT`, which is
`StreamKeyOk` without the round count `rounds` (`hGoodStreamT_of_keyOk`).

`nizk_hidingSingle_concreteT` is `nizk_hidingSingle_concrete` with `HGoodStreamT` in place of
`HGoodStream`, at the same games and the same loss, for `rOf pk ≤ |pubSchedule|`: the view map
of the truncated rounds with the reader `erRecT` is the key's view map `viewK` (`friV_recRsT`),
so `nizk_hidingSingle_sub` applies at the truncated rounds.

The model rolls layer `k + 1` in at round `k + 1` (`rollAt`, `LevelMatch`): the layers sit on the
levels `cumLogArity 0, …, cumLogArity (rOf pk)` of the schedule, in order, and the rounds past
`rOf pk` fold with nothing rolled in. A key whose layer heights skip a fold level is outside the
model. `CryptixTest/CertiFRI/Stark/V6ZkRounds.lean` checks `rOf pk ≤ |pubSchedule|` and the layers at
rounds `0, …, rOf pk` on the three hiding fixtures.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

variable {w S P WR kOpen mw mo nR : ℕ}

/-- **The good-record condition at the stream run, at the truncated rounds** `recRsT`. -/
def HGoodStreamT (pk : ProvingKey) (D : NumData (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZk.Layout (nOf pk) w S P (rOf pk))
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
      (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L) (recRsT pk.pub (rOf pk))
      (recQ pk.pub) Pq (fun _ => recSc pk.pub (rOf pk))
      (toCRec pk cl (streamChal pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) cl
        σ ω))

/-- **What the good-record condition at the truncated rounds needs beyond `KeyOk`**:
`StreamKeyOk` without the round count. -/
structure StreamKeyOkT (pk : ProvingKey) (D : NumData (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZk.Layout (nOf pk) w S P (rOf pk))
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (oR : Fin (2 ^ kOpen)) (a : ℕ) : Prop where
  /-- The randomizer group of the algebraic sample is that of the layout. -/
  oR_eq : oR.val = L.oR
  /-- At least four randomizer columns. -/
  wr : 4 ≤ WR
  /-- The randomizer group and columns lie within the bounds of the record. -/
  recW : WR ≤ mw
  recO : L.oR < mo
  /-- The record holds the first folding challenge. -/
  recR : 0 < nR
  /-- The randomizer group and columns lie within the claims. -/
  claimW : WR ≤ maxWidth (shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre)
  claimO : L.oR < maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
    (shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre)
  /-- The floor at every layer. -/
  floor : ∀ h, pk.pub.sys.fri.numQueries * 2 ^ max a 1 + 2 * 3 ≤ 2 ^ (keyShape pk.pub).logN h
  /-- At least two queries. -/
  queries : 2 ≤ pk.pub.sys.fri.numQueries
  /-- The first log arity is at most `max a 1`. -/
  arity0 : (pubSchedule pk.pub).getD 0 1 ≤ max a 1
  /-- The randomizer layer is on the first level. -/
  lvl0 : L.lvl 0 = 0
  /-- The conditions of `FriShapeOk` on `Pq` at the records of runs. -/
  qp : ∀ cl c j i, j < i → i ≤ rOf pk → ∀ y ∈ recQ pk.pub
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c) j,
    y ^ mrSeg (recRs2 pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c))
      j i ∈ Pq (toCRec pk cl c) i
  pq1 : ∀ cl c, (Pq (toCRec pk cl c) 1).card ≤ pk.pub.sys.fri.numQueries
  pqBase : ∀ cl c, ∀ y ∈ Pq (toCRec pk cl c) 1, y ∈ (algebraMap GoldilocksField Fp3Model).range
  pt : ∀ cl c (k : Fin (rOf pk)), ∀ y ∈ Pq (toCRec pk cl c) ((k : ℕ) + 1),
    recSc pk.pub (rOf pk) k * y ∈ rollPts (decOf (WR := WR) (circK (S := S) (P := P) pk D)
      (numAtOf D) L (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c)) k
  nW : ∀ cl c (k : Fin (rOf pk)), (rollDeg (circK (S := S) (P := P) pk D) k - 1) *
    mrSeg (recRs2 pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cl c)) 0
      ((k : ℕ) + 1) < 2 * (circK (S := S) (P := P) pk D).N 0 - 1

/-- **The good-record condition at the truncated rounds** from `KeyOk` and `StreamKeyOkT`. -/
theorem hGoodStreamT_of_keyOk (pk : ProvingKey) (D : NumData (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZk.Layout (nOf pk) w S P (rOf pk))
    (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (fuel nF B : ℕ) (oR : Fin (2 ^ kOpen)) {a : ℕ}
    (hok : KeyOk (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (hs : StreamKeyOkT (S := S) (P := P) (WR := WR) pk D pre L Pq oR a) :
    HGoodStreamT (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W Dfin Pq fuel
      nF B oR := by
  intro cl σ ω hb
  have hsh := keyShape_ok hok.shape
  have h0 : 0 < (pubSchedule pk.pub).length := hok.rounds
  have ha0 : 1 ≤ (pubSchedule pk.pub).getD 0 1 := by
    rw [List.getD_eq_getElem _ _ h0]
    exact hok.arities _ (List.getElem_mem h0)
  have hcs : ∀ x z, claimShape (clOf pk (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) x z) =
      shapeOf (S := S) (P := P) (WR := WR) pk D.cl pre := fun x z =>
    claimShape_clOf_dummy (S := S) (P := P) (WR := WR) pk D.cl pre W Dfin hok.preFixed x z
  have hmwD : ∀ x z, WR ≤ mwOf pk (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) x z :=
    fun x z => by unfold mwOf; rw [hcs]; exact hs.claimW
  have hmoD : ∀ x z, L.oR < moOf pk (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) x z :=
    fun x z => by unfold moOf; rw [hcs]; exact hs.claimO
  have hkD : ∀ x z,
      tensorNumChallenges (moOf pk (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) x z) =
        kOpen :=
    fun x z => by unfold moOf; rw [hcs]; exact hok.kOpenEq
  have hN : ∀ h, (circK (S := S) (P := P) pk D).N h = 2 ^ (keyShape pk.pub).logN h :=
    fun _ => rfl
  have hDen : ∀ i, (circK (S := S) (P := P) pk D).Den i =
      X ^ (circK (S := S) (P := P) pk D).N ((circK (S := S) (P := P) pk D).lay i) - 1 :=
    fun i => by simp only [circK, HShape.circuit, map_one]
  have htoAlg : ∀ cl c, toAlgK pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      pk cl c) = scaleβ (recT pk.pub 0) (algSampleRC kOpen c) := fun _ _ => rfl
  have hG := friGoodAt_runChalOfT pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin)
    (circK (S := S) (P := P) pk D) (numAtOf D) L Pq oR (toAlgK pk) htoAlg hs.oR_eq
    hs.wr hs.recW hs.recO hs.recR hmwD hmoD hkD (keyShape pk.pub).logN hN (fun h => (hsh h).2)
    hok.logMax hDen hs.floor hs.queries h0 hok.layers ha0 hs.arity0 hs.lvl0 hs.qp hs.pq1
    hs.pqBase hs.pt hs.nW
  exact hG _ (saltsOf σ) cl hb

open Classical in
/-- **Zero knowledge of the hiding single proof at the concrete maps of the key, with the
folding rounds truncated at the last roll-in**: `nizk_hidingSingle_concrete` with `HGoodStreamT`
in place of `HGoodStream`, for a schedule of at least `rOf pk` rounds. -/
theorem nizk_hidingSingle_concreteT (pk : ProvingKey) (D : NumData (nOf pk) w)
    (Num₀ : NumFam (nOf pk) w P) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZk.Layout (nOf pk) w S P (rOf pk)) (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (fuel nF B : ℕ)
    (hok : KeyOk (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (hle : rOf pk ≤ (pubSchedule pk.pub).length)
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
  have hV := friV_recRsT (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
    (q := pk.pub.sys.fri.numQueries) pk.pub (rOf pk) Pq (recSc pk.pub (rOf pk)) hle
  rw [show viewK pk Pq = friV (recRsT pk.pub (rOf pk)) (recCw pk.pub) (recQ pk.pub) Pq
      (fun _ => recSc pk.pub (rOf pk)) (erRecT pk.pub (rOf pk) Pq) from hV.symm]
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
    (recRsT pk.pub (rOf pk)) (recCw pk.pub) (recQ pk.pub) Pq (fun _ => recSc pk.pub (rOf pk))
    (erRecT pk.pub (rOf pk) Pq)
    (algLay2 pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin)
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
      rw [hV, ← h.1.1]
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
      rw [hV, ← h.1.1]
      exact roundRowsAgree_honest_lay2 pk _ (numAtOf D) D.cl pre L W _ Dfin Pq claimsOf wt c r)
    hh A1 A2 hA1 hA2

end Cryptix.CertiFRI.Zk.WholeProof
