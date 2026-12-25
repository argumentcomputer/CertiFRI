import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFriVals2
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLay

/-!
# The concrete shifted honest algebraic part, its layout, and `LayReproducesP`

`algHonest2` is the honest algebraic part on the layout of the key with the folding rounds of the
shifted model (`honestFri2`, `honestFin2`), `algLay2` the layout of a view with the final
polynomial composed with `t_R · X` (`layFin2`), and the view map is `friV` with the rounds
`recRs2` and the reading `erRec2`.

The roll-in of layer `k + 1` is `W_k(sc_k · X)`. The verifier's reduced opening of that layer is
taken at the shifted point `s · u'` of the unshifted subgroup point `u'`, while layer `k + 1` is
evaluated at `t_{k+1} · u'`; so the rescaling is `sc_k = s ^ (1 - 2 ^ cum_{k+1})` (`recSc`), with
`sc_k · t_{k+1} = s` (`recSc_mul_recT`).

* `friRow_reproduce2`: the laid-out codeword of round `i` has the honest rows, in full, at the
  rows the queries read;
* `fin_reproduce2`: the laid-out final polynomial is the honest one;
* `layReproduces2`: **`LayReproducesP`** at the claims of the witness.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Polynomial

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-! ## The rescaling of the roll-ins -/

section Scale

/-- The rescaling of roll-in `k`: `s ^ (1 - 2 ^ cum_{k+1})`. -/
noncomputable def recSc (pub : SinglePublic) (R : ℕ) : Fin R → Fp3Model := fun k =>
  algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod TwoAdicOps.cosetShift) ^
    ((1 : ℤ) - 2 ^ cumLogArity (pubSchedule pub) (k.val + 1))

/-- `sc_k · t_{k+1} = s`. -/
theorem recSc_mul_recT (pub : SinglePublic) (k : Fin R) :
    recSc pub R k * recT pub (k.val + 1) =
      algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod TwoAdicOps.cosetShift) := by
  have hs : algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod TwoAdicOps.cosetShift) ≠ 0 :=
    by rw [← recT_zero pub]; exact recT_ne_zero pub 0
  unfold recSc recT
  rw [map_pow, ← zpow_natCast, ← zpow_add₀ hs]
  push_cast
  rw [sub_add_cancel, zpow_one]

end Scale

section Lay

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)

/-- The view map of the shifted model: the multi-arity FRI view of the rounds `recRs2`, read
through `erRec2`. -/
noncomputable def viewMap2 :
    (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub)) →
      Fp3Model[X] → (Fin R → Fp3Model[X]) → FriRead :=
  friV (recRs2 pk.pub) (recCw pk.pub) (recQ pk.pub) Pq (fun _ => sc) (erRec2 pk.pub Pq)

/-- **The shifted honest algebraic part** on the layout of the key, with the claims of the
witness. -/
noncomputable def algHonest2 (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P)
    (r : Rand C₀ WR) : HidingAlg :=
  algOf pk.pub W (honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
    (claimsOf wt) wt r
    (honestFri2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc wt r)
    (honestFin2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc D wt r))

/-- **The layout of a view** of the shifted model. -/
noncomputable def algLay2 (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    HidingAlg :=
  algOf pk.pub W (viewVals cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre v
    (layFri pk.pub v.2.2) (layFin2 pk.pub D v.2.2))

end Lay

/-! ## The folding rounds and the final polynomial -/

section Rounds

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (L : DecodeZk.Layout n w S P R) (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)
  (cls : ByteZk.Claims) (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR)

/-- **The laid-out codeword of round `i` has the honest rows at the rows the queries read**, all
`2 ^ a` entries. -/
theorem friRow_reproduce2 {i : ℕ} (hi : i < (pubSchedule pk.pub).length)
    (t : Fin pk.pub.sys.fri.numQueries) :
    honestFri2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
        (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt cls L sc wt r c.stark c.sched
        (betasBefore c.betas i) i (friRow pk.pub i (c.indices.getD t.val 0)) =
      layFri pk.pub (viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L)
          (viewMap2 pk sc Pq) cls wt c r).2.2 c.stark c.sched (betasBefore c.betas i) i
        (friRow pk.pub i (c.indices.getD t.val 0)) := by
  unfold honestFri2 layFri
  congr 1
  refine List.map_congr_left fun s hs => congrArg eOf ?_
  rw [layerOf_betasBefore2]
  have hlen : i < (recRs2 pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      pk cls c)).length := by
    rw [length_recRs2]
    exact hi
  have hmem : algebraMap GoldilocksField Fp3Model (friPt pk.pub i
      (friRow pk.pub i (c.indices.getD t.val 0) * 2 ^ arityAt pk.pub i + s)) ∈
      recQ pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c) i :=
    mem_recQ_toRec pk.pub cls c hi t (List.mem_range.mp hs)
  simp only [viewAtP, realView, viewMap2, friV, erRec2, hlen, ↓reduceDIte]
  rw [readQ_mem _ hmem]
  rfl

/-- The last layer of the view is the last layer of the shifted model. -/
theorem viewFin2 :
    (viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L)
      (viewMap2 pk sc Pq) cls wt c r).2.2.2 =
      layerOf2 pk.pub C₀ numAt L sc wt r
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)
        (pubSchedule pk.pub).length := by
  rw [← length_recRs2 pk.pub
    (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)]
  rfl

/-- **The laid-out final polynomial is the honest one.** -/
theorem fin_reproduce2 :
    honestFin2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
        (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt cls L sc D wt r c.stark c.sched
        c.betas =
      layFin2 pk.pub D (viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L)
          (viewMap2 pk sc Pq) cls wt c r).2.2 c.stark c.sched c.betas := by
  unfold honestFin2 layFin2
  rw [viewFin2, layerOf2_recAt_betas]

end Rounds

/-! ## `LayReproducesP` -/

section Reproduces

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (hL : LevelsOk pk.pub C₀ L) (W : AlgWidths)
  (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR)

/-- The view of the shifted honest prover at `c`, with the claims of the witness. -/
noncomputable abbrev viewOf2 :
    HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)) FriRead :=
  viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L) (viewMap2 pk sc Pq)
    (claimsOf wt) wt c r

include hL in
/-- **`LayReproducesP` for the concrete shifted maps**, at the claims of the witness. -/
theorem layReproduces2 (hmain : MainFixed cl wt) :
    LayReproducesP C₀ (numOfRec numAt) pk
      (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf)
      (toCRec pk) (decOf (WR := WR) C₀ numAt L) (viewMap2 pk sc Pq)
      (algLay2 pk C₀ numAt cl pre L W D) (claimsOf wt) wt := by
  intro c r
  have hop := opened_viewVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
    (claimsOf wt) L (viewMap2 pk sc Pq) wt hmain c r
    (honestFri2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc wt r)
    (honestFin2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc D wt r)
    (layFri pk.pub (viewOf2 pk C₀ numAt L sc Pq claimsOf wt c r).2.2)
    (layFin2 pk.pub D (viewOf2 pk C₀ numAt L sc Pq claimsOf wt c r).2.2)
  refine algPart_ext hop rfl ?_ ?_ ?_
  · exact inputRows_reproduce pk C₀ numAt cl pre (claimsOf wt) L hL W (viewMap2 pk sc Pq) wt c r
      _ _ _ _ hmain
  · unfold algPartAt
    dsimp only
    simp only [algHonest2, algLay2, algOf] at hop ⊢
    rw [← hop, scheduleOfShape_claimsOfRun]
    refine congrArg List.toArray (List.map_congr_left fun i hi => ?_)
    have hi' : i < (pubSchedule pk.pub).length := List.mem_range.mp hi
    unfold sibVals
    refine congrArg (Array.ofFn (n := pk.pub.sys.fri.numQueries)) (funext fun t => ?_)
    exact congrArg (fun row => siblingsAt row _ _)
      (friRow_reproduce2 pk C₀ numAt L sc Pq (claimsOf wt) wt c r hi' t)
  · exact fin_reproduce2 pk C₀ numAt L sc D Pq (claimsOf wt) wt c r

end Reproduces

end Cryptix.CertiFRI.Zk.WholeProof
