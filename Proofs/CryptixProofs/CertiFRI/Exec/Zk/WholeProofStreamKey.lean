import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMain
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamGood

/-!
# The good-record condition at the stream run, for the key

`HGoodStream` from `KeyOk` and `StreamKeyOk`, by `friGoodAt_runChalOf` at the oracle of the
stream run's log. `StreamKeyOk` collects what `KeyOk` does not give:

* the randomizer group and its `W_R ≥ 4` columns within the bounds of the record and within the
  widest matrix and the most opening groups of the claims of the reference zeros;
* the floor `q · 2 ^ max a 1 + 2 · 3 ≤ 2 ^ logN h` at every layer, `q ≥ 2`, and a first log arity
  at most `max a 1`;
* one folding round per roll-in layer (`rounds`); by `length_eq_of_friGoodAt` this is necessary
  for any record to be good;
* the randomizer layer on the first level;
* the conditions of `FriShapeOk` on the point sets `Pq` at the records of runs.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Polynomial

variable {w S P WR kOpen mw mo nR : ℕ}

/-- **What the good-record condition at the stream run needs beyond `KeyOk`.** -/
structure StreamKeyOk (pk : ProvingKey) (D : NumData (nOf pk) w)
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
  /-- One folding round per roll-in layer. -/
  rounds : (pubSchedule pk.pub).length = rOf pk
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

/-- **The good-record condition at the stream run** from `KeyOk` and `StreamKeyOk`. -/
theorem hGoodStream_of_keyOk (pk : ProvingKey) (D : NumData (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZk.Layout (nOf pk) w S P (rOf pk))
    (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (fuel nF B : ℕ) (oR : Fin (2 ^ kOpen)) {a : ℕ}
    (hok : KeyOk (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (hs : StreamKeyOk (S := S) (P := P) (WR := WR) pk D pre L Pq oR a) :
    HGoodStream (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W Dfin Pq fuel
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
  have hG := friGoodAt_runChalOf pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin)
    (circK (S := S) (P := P) pk D) (numAtOf D) L Pq oR (toAlgK pk) htoAlg hs.oR_eq
    hs.wr hs.recW hs.recO hs.recR hmwD hmoD hkD (keyShape pk.pub).logN hN (fun h => (hsh h).2)
    hok.logMax hDen hs.floor hs.queries hs.rounds hok.layers ha0 hs.arity0 hs.lvl0 hs.qp hs.pq1
    hs.pqBase hs.pt hs.nW
  exact hG _ (saltsOf σ) cl hb

end Cryptix.CertiFRI.Zk.WholeProof
