import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfKeyOk3
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkKeyPre2

/-!
# The key-level facts with fixed traces, from the key data

Matrix `j` of the fixed batch is the opening of circuit `ci = preSlots[j]` (`claims_three`). When
the slots are the ranks (`slotsB`), its rows are entry `j` of the opened fixed traces, which for
`keyPre2` are the values at `ζ` (and at `g ζ` for an active circuit, `g` the generator of its
trace domain) of the fixed polynomials of `ci` (`fixPolys`): the interpolants `domInterp (keyK c)`
of the values `fv c` of an active circuit, `inactFixed` of an inactive one. So every opening point
of the fixed batch is honest for these polynomials (`fixClaims_keyPre2`).

* `fixPolys`, `fpOf`: the fixed polynomials of circuit `ci`, of matrix `j`;
* `slot_of_slotsB`: the slot of `preSlots[j]` is `j`;
* `fixClaims_keyPre2`: **the field `fixClaims` of `KeyOk3`** with `pre := keyPre2`;
* `toZMod_lagrangeEval`, `gOf_eval_domInterp`: the Lagrange formula of the check is the value of
  the interpolant;
* `fvT`, `fviT`: the values of the fixed columns read off the fixed traces `T`;
* `fixRow_eq`, `fixLay_of_fixLayB`: **the field `fixLay`** from `fixLayB`, when the key's fixed
  matrices are the checked matrices (`pk.fixed = ms.map toMatrix`, the keygen hypothesis);
* `keyOk3_of`: **`KeyOk3`** for the key's circuit.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Polynomial

/-! ## The fixed polynomials -/

section Polys

variable (pk : ProvingKey)

/-- Circuit `ci` is active. -/
abbrev ActC (ci : ℕ) : Prop :=
  (activeIndices pk.pub.active).idxOf ci < nOf pk ∧ pk.pub.active.getD ci false = true

variable (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) (fvi : ℕ → ℕ → ℕ → GoldilocksField)

/-- **The fixed polynomials of circuit `ci`**: the interpolants of its fixed columns on its trace
domain, from `fv` when it is active, from `fvi` otherwise. -/
noncomputable def fixPolys (ci : ℕ) : List GoldilocksField[X] :=
  if h : ActC pk ci then
    List.ofFn fun j : Fin (pk.pub.sys.circuits.getD ci default).preprocessedWidth =>
      domInterp (keyK pk ⟨_, h.1⟩) (fv ⟨_, h.1⟩ j)
  else List.ofFn fun j : Fin (pk.pub.sys.circuits.getD ci default).preprocessedWidth =>
    inactFixed pk fvi ci j

/-- The fixed polynomials of matrix `j` of the fixed batch. -/
noncomputable def fpOf (j : ℕ) : List GoldilocksField[X] :=
  fixPolys pk fv fvi ((preSlots pk).getD j 0)

end Polys

/-! ## The opened rows -/

section Rows

theorem slot_of_slotsB {sys : System Goldilocks Digest} (h : ZkFixedChecks.slotsB sys = true)
    {j ci : ℕ} (hj : (ZkFixedChecks.preSlots sys)[j]? = some ci) :
    sys.preprocessedIndices.getD ci none = some j := by
  unfold ZkFixedChecks.slotsB at h
  have := List.all_eq_true.mp h (ci, j) (List.mem_zipIdx_iff_getElem?.mpr hj)
  simpa using this

variable (pk : ProvingKey) (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField)
  (fvi : ℕ → ℕ → ℕ → GoldilocksField)

/-- **The opened fixed rows of `keyPre2`** at matrix `j` are those of circuit `preSlots[j]`. -/
theorem preprocessedRows_keyPre2 (hs : ZkFixedChecks.slotsB pk.pub.sys = true) (sr : StarkRun)
    (ch : StarkChal) {j ci : ℕ} (hj : (preSlots pk)[j]? = some ci) :
    preprocessedRows pk.pub.sys (shardWith pk.pub sr (preOp (keyPre2 pk fv fvi ch)) emptyFri) ci =
      preRows2 pk fv fvi ci (GoldilocksExt3.toModel ch.zeta) := by
  unfold preprocessedRows
  rw [slot_of_slotsB hs hj]
  simp [shardWith, preOp, keyPre2, Array.getD_eq_getD_getElem?, hj]

theorem evalsAt_keyFixed (c : Fin (nOf pk)) (pw : ℕ) (z : Fp3Model) :
    (Array.ofFn fun j : Fin pw => eOf ((keyFixed pk fv c j).eval z)) =
      evalsAt z (List.ofFn fun j : Fin pw => domInterp (keyK pk c) (fv c j)) := by
  apply Array.ext
  · simp [evalsAt]
  · intro i h1 h2
    simp [evalsAt, keyFixed, eval_map_algebraMap]

theorem evalsAt_inactFixed (ci pw : ℕ) (z : Fp3Model) :
    (Array.ofFn fun j : Fin pw => eOf (aeval z (inactFixed pk fvi ci j))) =
      evalsAt z (List.ofFn fun j : Fin pw => inactFixed pk fvi ci j) := by
  apply Array.ext
  · simp [evalsAt]
  · intro i h1 h2
    simp [evalsAt]

theorem idxOf_of_idxOf? {l : List ℕ} {a i : ℕ} (h : l.idxOf? a = some i) : l.idxOf a = i := by
  unfold List.idxOf? at h
  exact (List.findIdx?_eq_some_iff_findIdx_eq.mp h).2

theorem actC_of_idxOf? {ci pos : ℕ} (h : (activeIndices pk.pub.active).idxOf? ci = some pos) :
    ActC pk ci ∧ (activeIndices pk.pub.active).idxOf ci = pos := by
  have hpos := idxOf_of_idxOf? h
  have hmem : ci ∈ activeIndices pk.pub.active := by
    have := (List.isSome_idxOf? (l := activeIndices pk.pub.active) (a := ci)).mp (by rw [h]; rfl)
    exact this
  refine ⟨⟨List.idxOf_lt_length_iff.mpr hmem, ?_⟩, hpos⟩
  unfold activeIndices at hmem
  simpa using (List.mem_filter.mp hmem).2

theorem not_actC_of_idxOf? {ci : ℕ} (h : (activeIndices pk.pub.active).idxOf? ci = none) :
    ¬ ActC pk ci := by
  intro ha
  have hn := List.idxOf?_eq_none_iff.mp h
  have := ha.1
  rw [List.idxOf_eq_length hn] at this
  exact lt_irrefl _ this

end Rows

/-! ## `fixClaims` -/

section Claims

variable (pk : ProvingKey) (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField)
  (fvi : ℕ → ℕ → ℕ → GoldilocksField)

/-- **Every opening point of the fixed batch is honest** for the fixed polynomials, with the
opened fixed traces `keyPre2`, when the slots are the ranks and every layer height is at most
`32`. -/
theorem fixClaims_keyPre2 (hsh : (keyShape pk.pub).Ok)
    (hs : ZkFixedChecks.slotsB pk.pub.sys = true) (c : RunChal)
    (cb : CommitmentOpening Ext Digest) (j : ℕ) (M : MatrixOpening Ext) (po : PointOpening Ext)
    (hcb : (claimsOfRun pk.pub (srAt c) (preOp (keyPre2 pk fv fvi c.stark)))[3]? = some cb)
    (hM : cb.matrices[j]? = some M) (hpo : po ∈ M.points) :
    PointHonest c.stark.zeta (fpOf pk fv fvi j) po := by
  rcases hpc : pk.pub.sys.preprocessedCommit with _ | cm
  · simp [claimsOfRun, openingClaimsZk, hpc] at hcb
  rw [claims_three pk _ _ hpc, Option.some.injEq] at hcb
  subst hcb
  simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hM
  obtain ⟨ci, hj, rfl⟩ := hM
  have hfp : fpOf pk fv fvi j = fixPolys pk fv fvi ci := by
    unfold fpOf
    rw [List.getD_eq_getElem?_getD, show (preSlots pk)[j]? = some ci from hj]
    rfl
  rw [hfp]
  unfold fixedMO at hpo
  rw [preprocessedRows_keyPre2 pk fv fvi hs _ _ hj] at hpo
  rcases hidx : (activeIndices pk.pub.active).idxOf? ci with _ | pos
  · simp only [hidx] at hpo
    have hna := not_actC_of_idxOf? pk hidx
    have h' := mem_points_matrixOpening hpo
    unfold preRows2 at h'
    rw [ite_eq_right hna] at h'
    simp only [fixPolys, dite_eq_right hna]
    rw [evalsAt_inactFixed] at h'
    exact pointHonest_one h'
  · simp only [hidx] at hpo
    obtain ⟨ha, hpos⟩ := actC_of_idxOf? pk hidx
    subst hpos
    have h' := mem_points_matrixOpening hpo
    rw [preRows2_active pk fv fvi ha] at h'
    unfold preRows at h'
    rw [dite_eq_left ha] at h'
    simp only [fixPolys, dite_eq_left ha]
    have hk : keyK pk ⟨_, ha.1⟩ ≤ 32 := by
      rw [keyK_eq]
      exact (hsh _).2
    have hg : twoAdicGen (keyK pk ⟨_, ha.1⟩) ≠ 0 :=
      (goldilocks_twoAdicGenerator_isPrimitiveRoot _ hk).ne_zero (by positivity)
    refine pointHonest_two (nx := nextPoint (F := Goldilocks)
      (pk.pub.logDegrees.getD ((activeIndices pk.pub.active).idxOf ci) 0) c.stark.zeta) hg ?_ ?_
    · rw [toModel_nextPoint]
      rfl
    · simp only [evalsAt_keyFixed] at h'
      exact h'

end Claims
/-! ## `fixLay` -/

section Lay

open Cryptix.CertiFRI.P3.FixedKeygen

theorem toZMod_sumTo (f : ℕ → Goldilocks) :
    ∀ n, Goldilocks.toZMod (sumTo f n) = ∑ i ∈ Finset.range n, Goldilocks.toZMod (f i)
  | 0 => by rw [sumTo, Goldilocks.toZMod_zero, Finset.sum_range_zero]
  | n + 1 => by rw [sumTo, Goldilocks.toZMod_add, toZMod_sumTo f n, Finset.sum_range_succ]

theorem toZMod_prodTo (f : ℕ → Goldilocks) :
    ∀ n, Goldilocks.toZMod (prodTo f n) = ∏ i ∈ Finset.range n, Goldilocks.toZMod (f i)
  | 0 => by rw [prodTo, Goldilocks.toZMod_one, Finset.prod_range_zero]
  | n + 1 => by rw [prodTo, Goldilocks.toZMod_mul, toZMod_prodTo f n, Finset.prod_range_succ]

theorem toZMod_npow (x : Goldilocks) :
    ∀ n, Goldilocks.toZMod (npow x n) = Goldilocks.toZMod x ^ n
  | 0 => by rw [npow, Goldilocks.toZMod_one, pow_zero]
  | n + 1 => by rw [npow, Goldilocks.toZMod_mul, toZMod_npow x n, pow_succ]

/-- **The executable Lagrange formula is the value of the Lagrange interpolant.** -/
theorem toZMod_lagrangeEval (n : ℕ) (x v : ℕ → Goldilocks) (z : Goldilocks) :
    Goldilocks.toZMod (lagrangeEval n x v z) =
      (Lagrange.interpolate (Finset.range n) (fun i => Goldilocks.toZMod (x i))
        (fun i => Goldilocks.toZMod (v i))).eval (Goldilocks.toZMod z) := by
  rw [Lagrange.interpolate_apply, eval_finsetSum, lagrangeEval, toZMod_sumTo]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Goldilocks.toZMod_mul, toZMod_prodTo, eval_mul, eval_C, Lagrange.basis, eval_prod,
    FixedKeygenEq.prod_erase_eq_prod_ite hi]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs
  · exact Goldilocks.toZMod_one
  · rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, Goldilocks.toZMod_mul,
      Goldilocks.toZMod_inv, Goldilocks.toZMod_sub, Goldilocks.toZMod_sub]

/-- **The executable Lagrange formula is the value of the interpolant on the trace domain.** -/
theorem gOf_eval_domInterp (k : ℕ) (v : ℕ → Goldilocks) (z : Goldilocks) :
    gOf ((domInterp k fun r => Goldilocks.toZMod (v r)).eval (Goldilocks.toZMod z)) =
      lagrangeEval (2 ^ k) (tracePoint k) v z := by
  have h := toZMod_lagrangeEval (2 ^ k) (tracePoint k) v z
  have hx : (fun i => Goldilocks.toZMod (tracePoint (F := Goldilocks) k i)) =
      fun r => twoAdicGen k ^ r := by
    funext r
    rw [tracePoint, toZMod_npow]
    rfl
  rw [hx] at h
  refine of_decide_eq_true ((goldilocks_refines.beq_iff _ _).mpr ?_)
  show Goldilocks.toZMod _ = Goldilocks.toZMod _
  rw [toZMod_gOf]
  exact h.symm

variable (pk : ProvingKey)

/-- The values of the fixed columns of the active circuits, read off the fixed traces `T`. -/
def fvT (T : FixedKeygen.FixedTrace Goldilocks) : Fin (nOf pk) → ℕ → ℕ → GoldilocksField :=
  fun c col r => Goldilocks.toZMod
    (((FixedKeygen.fixedRows T ((activeIndices pk.pub.active).getD c 0)).getD r #[]).getD col 0)

/-- The values of the fixed columns of every circuit, read off the fixed traces `T`. -/
def fviT (T : FixedKeygen.FixedTrace Goldilocks) : ℕ → ℕ → ℕ → GoldilocksField :=
  fun ci col r => Goldilocks.toZMod (((FixedKeygen.fixedRows T ci).getD r #[]).getD col 0)

theorem ofFn_eq_map_ofFn {α β : Type} {m : ℕ} (F : Fin m → β) (f : Fin m → α) (g : α → β)
    (h : ∀ i, F i = g (f i)) : Array.ofFn F = ((List.ofFn f).map g).toArray := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp [h]

/-- **The row of the check is the extension of the fixed polynomials.** -/
theorem fixRow_eq (T : FixedKeygen.FixedTrace Goldilocks) (ci h rr : ℕ) :
    ZkFixedChecks.fixRow pk.pub.sys pk.pub.active pk.pub.logDegrees T ci h rr =
      ldeRow (pubLogMaxHeight pk.pub) h (fixPolys pk (fvT pk T) (fviT T) ci) rr := by
  have hiff : ZkFixedChecks.isAct pk.pub.active ci = true ↔ ActC pk ci := by
    simp only [ZkFixedChecks.isAct, ZkConcreteChecks.nAct, ActC, nOf, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨of_decide_eq_true h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨decide_eq_true h1, h2⟩
  have hN : ZkConcreteChecks.logMax pk.pub.sys pk.pub.active pk.pub.logDegrees =
      pubLogMaxHeight pk.pub := rfl
  by_cases ha : ActC pk ci
  · have hci : (activeIndices pk.pub.active).getD
        ((activeIndices pk.pub.active).idxOf ci) 0 = ci := by
      rw [List.getD_eq_getElem _ _ ha.1, List.getElem_idxOf]
    unfold ZkFixedChecks.fixRow ZkFixedChecks.fixK ldeRow fixPolys
    rw [ite_eq_left (hiff.mpr ha), dite_eq_left ha]
    dsimp only
    rw [hN]
    refine ofFn_eq_map_ofFn _ _ _ fun col => ?_
    rw [← gOf_eval_domInterp]
    refine congrArg (fun p => gOf (Polynomial.eval _ p)) ?_
    refine congrArg (domInterp _) ?_
    funext r
    simp only [fvT, hci]
  · have hb : ¬ ZkFixedChecks.isAct pk.pub.active ci = true := fun h => ha (hiff.mp h)
    unfold ZkFixedChecks.fixRow ZkFixedChecks.fixK ldeRow fixPolys
    rw [ite_eq_right hb, dite_eq_right ha]
    dsimp only
    rw [hN]
    refine ofFn_eq_map_ofFn _ _ _ fun col => ?_
    rw [← gOf_eval_domInterp]
    rfl

/-- **`fixLay` from the runnable check**: when the key's fixed matrices are the matrices `ms`
and `ms` passes `fixLayB` with the fixed traces `T`, the fixed tree is the layout of batch `3`
whose rows are the extension of the fixed polynomials of the values of `T`. -/
theorem fixLay_of_fixLayB (T : FixedKeygen.FixedTrace Goldilocks)
    (ms : List (RowsMatrix Goldilocks))
    (hB : ZkFixedChecks.fixLayB pk.pub.sys pk.pub.active pk.pub.logDegrees T ms = true)
    (hms : pk.fixed = ms.map FixedKeygenEq.toMatrix) :
    ∃ (wd : ℕ → ℕ) (rows : ℕ → ℕ → Array Goldilocks),
      pk.fixed = layBatch pk.pub 3 wd rows ∧
        ∀ j < ((pubLogDegrees pk.pub).getD 3 []).length, ∀ rr < 2 ^ hgtOf pk.pub 3 j,
          rows j rr = ldeRow (pubLogMaxHeight pk.pub) (hgtOf pk.pub 3 j)
            (fpOf pk (fvT pk T) (fviT T) j) rr := by
  unfold ZkFixedChecks.fixLayB at hB
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hB
  obtain ⟨hlen, hall⟩ := hB
  have hlen' : ms.length = ((pubLogDegrees pk.pub).getD 3 []).length := hlen
  have hall' : ∀ j < ((pubLogDegrees pk.pub).getD 3 []).length,
      (ms.getD j ZkFixedChecks.noMat).logHeight = hgtOf pk.pub 3 j ∧
        ∀ rr < 2 ^ (ms.getD j ZkFixedChecks.noMat).logHeight,
          (ms.getD j ZkFixedChecks.noMat).row rr =
            ZkFixedChecks.fixRow pk.pub.sys pk.pub.active pk.pub.logDegrees T
              ((preSlots pk).getD j 0) (ms.getD j ZkFixedChecks.noMat).logHeight rr :=
    fun j hj => ⟨(hall j hj).1, fun rr hrr => (hall j hj).2 rr hrr⟩
  refine ⟨fun j => (ms.getD j ZkFixedChecks.noMat).width,
    fun j => (ms.getD j ZkFixedChecks.noMat).row, ?_, ?_⟩
  · rw [hms]
    unfold layBatch
    apply List.ext_getElem
    · simpa using hlen'
    · intro j h1 h2
      have hm : j < ms.length := by simpa using h1
      have hh := (hall' j (hlen' ▸ hm)).1
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hm] at hh ⊢
      unfold FixedKeygenEq.toMatrix
      rw [hh]
      rfl
  · intro j hj rr hrr
    have hh := (hall' j hj).1
    have hr := (hall' j hj).2 rr (by rw [hh]; exact hrr)
    dsimp only
    rw [hr, hh, fixRow_eq]
    rfl

end Lay
/-! ## `KeyOk3` -/

section Key

variable {w S P : ℕ} (pk : ProvingKey)

/-- **The key-level facts with fixed traces for the key's circuit**, the opened fixed traces
`keyPre2` and the fixed polynomials of the fixed traces `T`: from the layer heights, a fixed
commitment, slots at the ranks, and the key's fixed matrices `ms` passing `fixLayB`. -/
theorem keyOk3_of (D : NumData (nOf pk) w) (T : FixedKeygen.FixedTrace Goldilocks)
    (ms : List (FixedKeygen.RowsMatrix Goldilocks)) (hsh : (keyShape pk.pub).Ok)
    (hfix : pk.pub.sys.preprocessedCommit.isSome = true)
    (hs : ZkFixedChecks.slotsB pk.pub.sys = true)
    (hB : ZkFixedChecks.fixLayB pk.pub.sys pk.pub.active pk.pub.logDegrees T ms = true)
    (hms : pk.fixed = ms.map FixedKeygenEq.toMatrix) :
    KeyOk3 (circK (S := S) (P := P) pk D) pk (keyPre2 pk (fvT pk T) (fviT T))
      (fpOf pk (fvT pk T) (fviT T)) where
  fixed := hfix
  act := rfl
  gen cc := by
    show _ = twoAdicGen ((keyShape pk.pub).logN ((keyShape pk.pub).lay cc))
    rw [keyShape_logN_lay]
    rfl
  gne h := (goldilocks_twoAdicGenerator_isPrimitiveRoot _ (hsh h).2).ne_zero (by positivity)
  fixClaims := fixClaims_keyPre2 pk _ _ hsh hs
  fixLay := fixLay_of_fixLayB pk T ms hB hms

end Key

end Cryptix.CertiFRI.Zk.WholeProof
