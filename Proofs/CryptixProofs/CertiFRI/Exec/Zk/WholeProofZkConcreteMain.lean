import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkSub
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcrete

/-!
# Zero knowledge of the hiding single proof at the concrete maps of a key

`nizk_hidingSingle_sub` instantiated with the concrete maps of the key `pk`:

* the circuit `circK pk D` of the key's shape `keyShape pk.pub`, the numerators `numAtOf D` read
  at the record (`numOfRec`), the mask reading `rdAdj`;
* the record map `toCRec`, the decoding `decOf`, the view map `viewMap2` (rounds `recRs2`,
  roll-in rescalings `recSc`), the honest engine `algHonest2`, its layout `algLay2`, the dummy
  `algDummy`;
* the algebraic sample `scaleβ (recT pk.pub 0) ∘ toAlgRec`, the first folding challenge scaled by
  the coset shift `t₀ = recT pk.pub 0 ≠ 0`;
* the salt table of the first domain (`lg + 1` heights, `2 ^ lg` rows, `lg = pubLogMaxHeight`),
  the dimension bounds `lg`, `|schedule|`, `tensorSize0` of the zeros of the layout.

The relation is `concreteRel` (`wholeRel` and an honest witness), at the loss
`lookupLoss D` of the witness. What remains:

* `KeyOk`: conditions on the key, the batch `D`, the layout and the bounds `fuel`, `nF`, `B`;
* `HGoodStream`: the good-record condition at the records of the stream run on the dummy.

The loss `zkLoss` is explicit: every term is a closed formula in the key's first domain `lg`, its
number of FRI queries and rounds, the tensor size `TS`, the widths `C1`, `kOpen`, the counts
`nF`, `B`, `fuel`, the tree height `hfix` of the fixed traces, the lookup count of `D`, and `Q1`,
`Q2`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-- The number of active circuits of the key. -/
abbrev nOf (pk : ProvingKey) : ℕ := (activeIndices pk.pub.active).length

/-- The number of layers of the key's shape, less one. -/
abbrev rOf (pk : ProvingKey) : ℕ := (pubLayers pk.pub).length - 1

variable {w S P WR kOpen mw mo nR : ℕ}

/-- **The circuit of the key**: the key's shape with the numerators of the batch `D` (the
numerators of the circuit of a record are those read at the record). -/
noncomputable abbrev circK (pk : ProvingKey) (D : NumData (nOf pk) w) :
    HCircuit GoldilocksField Fp3Model 3 (nOf pk) w S P (rOf pk) :=
  (keyShape pk.pub).circuit (S := S) (numAtOf (P := P) D 0 0 0 0)

/-- The tensor size of the zeros of the layout. -/
abbrev tsOf (pk : ProvingKey) (cl : Fin (nOf pk) → ColLayout w)
    (pre : StarkChal → Array (Array (Array Ext))) : ℕ :=
  tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)

/-- The claim shape of the zeros of the layout at the reference run. -/
abbrev shapeOf (pk : ProvingKey) (cl : Fin (nOf pk) → ColLayout w)
    (pre : StarkChal → Array (Array (Array Ext))) : ClaimShape :=
  claimShape (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre))

/-- The number of column challenges of the widest matrix. -/
abbrev c1Of (pk : ProvingKey) (cl : Fin (nOf pk) → ColLayout w)
    (pre : StarkChal → Array (Array (Array Ext))) : ℕ :=
  tensorNumChallenges (maxWidth (shapeOf (S := S) (P := P) (WR := WR) pk cl pre))

/-- **The conditions on the key**, the batch `D`, the layout `(pre, L)` and the bounds. -/
structure KeyOk (pk : ProvingKey) (D : NumData (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZk.Layout (nOf pk) w S P (rOf pk))
    (fuel nF B : ℕ) : Prop where
  /-- Every layer height is between `2` and `32`. -/
  shape : keyShapeOk pk.pub = true
  /-- Every matrix sits at the level of its layer. -/
  levels : levelsOkB pk.pub (keyShape pk.pub) L.lvl = true
  /-- At least two layers. -/
  layers : 0 < rOf pk
  /-- At least one quotient slice. -/
  slices : 1 ≤ S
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
  /-- The numerators fit `S` quotient slices. -/
  numDeg : ∀ c, (max (D.circ c).lookupGroupSize 1 + 1) *
    max (maxNodeDeg (2 * 2 ^ D.k c - 1) (2 ^ D.k c - 1) (D.circ c).graph.nodes)
      (max (2 * 2 ^ D.k c - 1)
        (2 ^ D.k c - 1 + (2 * 2 ^ (keyShape pk.pub).logN (keyShape pk.pub).lm - 1))) <
    (S + 1) * 2 ^ D.k c
  /-- The lookup columns hold one extension element per lookup group. -/
  wid : ∀ c, lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
    (D.cl c).stage2.length
  /-- The lookup columns are distinct. -/
  nodup : ∀ c, (D.cl c).stage2.Nodup
  /-- The lookup columns are not main columns. -/
  disj : ∀ c, ∀ i ∈ (D.cl c).stage2, i ∉ (D.cl c).main

/-- The view map of the key. -/
noncomputable abbrev viewK (pk : ProvingKey)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model) :=
  viewMap2 (R := rOf pk) pk (recSc pk.pub (rOf pk)) Pq

/-- The dummy of the key. -/
abbrev dummyK (pk : ProvingKey) (D : NumData (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (W : AlgWidths) (Dfin : ℕ) : HidingAlg :=
  algDummy pk (nOf pk) S P WR D.cl pre W Dfin

/-- The algebraic sample of a record: its first folding challenge scaled by the coset shift. -/
noncomputable abbrev toAlgK (pk : ProvingKey)
    (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub)) :
    DecodeZk.AlgSample kOpen :=
  scaleβ (recT pk.pub 0) (toAlgRec x)

/-- **The good-record condition at the stream run**: at every claims, salts of the table of the
first domain and answers, if the algebraic sample of the record of the stream run on the dummy is
neither `AlgBad` (for the randomizer group `oR`) nor `BetaBad`, the record is good: `HGoodM rdAdj`
of its decoding `decOf` for its circuit, and `FriGood` for the rounds `recRs2`, the query sets
`recQ`, the point sets `Pq` and the rescalings `recSc`. -/
def HGoodStream (pk : ProvingKey) (D : NumData (nOf pk) w)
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
      (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L) (recRs2 pk.pub)
      (recQ pk.pub) Pq (fun _ => recSc pk.pub (rOf pk))
      (toCRec pk cl (streamChal pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) cl
        σ ω))

/-- **The loss of the concrete theorem**, `lg = pubLogMaxHeight`, `q` the number of queries,
`nRd` the number of folding rounds, `TS` the tensor size, `Mz = 3 · treeQ lg + 3 · extQ`. -/
noncomputable def zkLoss (lg q nRd TS C1 kOpen fuel nF B hfix Q1 Q2 : ℕ) (εL : ℝ) : ℝ :=
  ((epsMemo q fuel lg (2 * 2 ^ lg) (2 * 2 ^ lg) lg (2 * 2 ^ lg) (2 * 2 ^ lg) nRd TS +
        epsMemo q fuel lg (2 * 2 ^ lg) (2 * 2 ^ lg) lg (2 * 2 ^ lg) (2 * 2 ^ lg) nRd TS +
        epsLay nF (lg + 1) (2 ^ lg) B +
        epsHid Q2 (memoQ q fuel lg nRd TS) nF (lg + 1) (2 ^ lg) B
          (epsMemo q fuel lg (2 * 2 ^ lg) (2 * 2 ^ lg) lg (2 * 2 ^ lg) (2 * 2 ^ lg) nRd TS)) +
      ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
          lawLoss fuel kOpen (3 * treeQ lg + 3 * extQ) (3 * treeQ lg + 3 * extQ + extQ)
            (3 * treeQ lg + 3 * extQ + extQ + (C1 + kOpen) * extQ + treeQ lg) C1) +
        (εL + (deltaZ (treeQ lg) + deltaZ (treeQ lg + extQ) + epsD (treeQ lg))))) +
    (treeQ hfix + Q1 : ℕ) *
      ((memoQ q fuel lg nRd TS * (((2 : ℕ) : ℝ) / Fintype.card Digest) +
          ((nF + 3) * (lg + 1) * 2 ^ lg : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) +
        (B * (((2 : ℕ) : ℝ) / Fintype.card Digest) +
          ((nF + 3) * (lg + 1) * 2 ^ lg : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))))

open Classical in
/-- **Zero knowledge of the hiding single proof at the concrete maps of the key**: under
`KeyOk` and `HGoodStream`, against an adversary whose phases make at most `Q1` and `Q2` queries,
the real game of the memoized prover on the shifted honest engine and the simulated game of the
per-mask simulator, for the relation `concreteRel`, differ by at most `zkLoss`. -/
theorem nizk_hidingSingle_concrete (pk : ProvingKey) (D : NumData (nOf pk) w)
    (Num₀ : NumFam (nOf pk) w P) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZk.Layout (nOf pk) w S P (rOf pk)) (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (fuel nF B : ℕ)
    (hok : KeyOk (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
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

/-- **The witness of the honest lookup trace satisfies `concreteRel`** under `KeyOk`, when its
main columns have degree below the trace heights, its plain rows satisfy the zeros, the lookup
sums balance against the claims, it publishes the claims and the table covers the fixed tree. -/
theorem concreteRel_of_keyOk (pk : ProvingKey) (D : NumData (nOf pk) w)
    (Num₀ : NumFam (nOf pk) w P) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZk.Layout (nOf pk) w S P (rOf pk)) (fuel nF B : ℕ)
    (hok : KeyOk (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (s : KStmt)
    (t0 : Fin (nOf pk) → Fin w → GoldilocksField[X])
    (hcl : claimsOf (logupWit (P := P) D t0 (accBG s.1)) = s.1)
    (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2)
    (htdeg : ∀ c i, (t0 c i).natDegree < 2 ^ D.k c)
    (hzero : ∀ (c : Fin (nOf pk)) (r : ℕ), r < 2 ^ D.k c → ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D t0 c r).getD z 0 = 0)
    (hbal : ∀ b g, (∀ (c : Fin (nOf pk)) (r : ℕ), r < 2 ^ D.k c → ∀ l ∈ (D.circ c).graph.lookups,
        messageVal b g (pBuf (P := P) D t0 c r) l ≠ 0) →
      accBG s.1 b g + ∑ c ∈ Finset.range (nOf pk), totAt (P := P) D t0 b g c = 0) :
    concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (keyShape pk.pub) Num₀
      D claimsOf pk (lookupLoss D) s (logupWit (P := P) D t0 (accBG s.1)) :=
  concreteRel_of_logupWit (keyShape pk.pub) (keyShape_ok hok.shape) D hok.hk hok.slices Num₀ pk
    claimsOf s t0 hcl hcov htdeg hok.plain hok.fixBase hok.wid hok.nodup hok.disj hok.pubs hzero
    hbal fun b g α => numDegOk_of_bound (keyShape pk.pub) D hok.hk hok.fixDeg hok.numDeg b g α _

end Cryptix.CertiFRI.Zk.WholeProof
