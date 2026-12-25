import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFriVals
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZk

/-!
# The concrete honest algebraic part, its layout, and `LayReproducesP`

`algHonest` is the honest algebraic part on the layout of the key (`algOf` of `honestVals` with
the honest folding rounds), `algLay` the layout of a view (`algOf` of `viewVals` with the rounds
read off the view's FRI part), and the view map is `friV` with the rounds of the record and the
reading `erRec`.

* `friRow_reproduce`: the laid-out codeword of round `i` has the honest rows, in full, at the rows
  the queries read;
* `fin_reproduce`: the laid-out final polynomial is the honest one;
* `layReproduces`: **`LayReproducesP`** at the claims of the witness, when the main columns do
  not depend on `(β, γ)` (`MainFixed`) and the layout puts each layer at the level of its
  matrices (`LevelsOk`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Polynomial

variable {n w S P R WR kOpen mw mo nR : ℕ}

section Lay

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)

/-- The record map. -/
abbrev toCRec : ByteZk.Claims → RunChal →
    Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) :=
  toRec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub)

/-- The view map: the multi-arity FRI view of the record's rounds, read through `erRec`. -/
noncomputable def viewMap :
    (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub)) →
      Fp3Model[X] → (Fin R → Fp3Model[X]) → FriRead :=
  friV (recRs pk.pub) (recCw pk.pub) (recQ pk.pub) Pq (fun _ => sc) (erRec pk.pub Pq)

/-- **The honest algebraic part** on the layout of the key, with the claims of the witness. -/
noncomputable def algHonest (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P)
    (r : Rand C₀ WR) : HidingAlg :=
  algOf pk.pub W (honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
    (claimsOf wt) wt r
    (honestFri (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc wt r)
    (honestFin (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc D wt r))

/-- **The layout of a view.** -/
noncomputable def algLay (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    HidingAlg :=
  algOf pk.pub W (viewVals cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre v
    (layFri pk.pub v.2.2) (layFin D v.2.2))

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
theorem friRow_reproduce {i : ℕ} (hi : i < (pubSchedule pk.pub).length)
    (t : Fin pk.pub.sys.fri.numQueries) :
    honestFri (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
        (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt cls L sc wt r c.stark c.sched
        (betasBefore c.betas i) i (friRow pk.pub i (c.indices.getD t.val 0)) =
      layFri pk.pub (viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L)
          (viewMap pk sc Pq) cls wt c r).2.2 c.stark c.sched (betasBefore c.betas i) i
        (friRow pk.pub i (c.indices.getD t.val 0)) := by
  unfold honestFri layFri
  congr 1
  refine List.map_congr_left fun s hs => congrArg eOf ?_
  rw [layerOf_betasBefore]
  have hlen : i < (recRs pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      pk cls c)).length := by
    rw [length_recRs]
    exact hi
  have hmem : algebraMap GoldilocksField Fp3Model (friPt pk.pub i
      (friRow pk.pub i (c.indices.getD t.val 0) * 2 ^ arityAt pk.pub i + s)) ∈
      recQ pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c) i :=
    mem_recQ_toRec pk.pub cls c hi t (List.mem_range.mp hs)
  simp only [viewAtP, realView, viewMap, friV, erRec, hlen, ↓reduceDIte]
  rw [readQ_mem _ hmem]
  rfl

theorem layerOf_recAt_betas (j : ℕ) :
    layerOf (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (q := pk.pub.sys.fri.numQueries)
        pk.pub C₀ numAt L sc wt r (recAt pk.pub cls c.stark c.sched c.betas) j =
      layerOf pk.pub C₀ numAt L sc wt r
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c) j := by
  unfold layerOf
  rw [topOf_recAt]
  rfl

/-- **The laid-out final polynomial is the honest one.** -/
theorem fin_reproduce :
    honestFin (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
        (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt cls L sc D wt r c.stark c.sched
        c.betas =
      layFin D (viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L)
          (viewMap pk sc Pq) cls wt c r).2.2 c.stark c.sched c.betas := by
  have hfin : (viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L)
      (viewMap pk sc Pq) cls wt c r).2.2.2 =
      layerOf pk.pub C₀ numAt L sc wt r
        (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)
        (pubSchedule pk.pub).length := by
    rw [← length_recRs pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)]
    rfl
  unfold honestFin layFin
  rw [hfin, layerOf_recAt_betas]

end Rounds
/-! ## `LayReproducesP` -/

section Reproduces

theorem algPart_ext {a b : AlgPart} (h1 : a.opened = b.opened) (h2 : a.accs = b.accs)
    (h3 : a.inputRows = b.inputRows) (h4 : a.siblings = b.siblings)
    (h5 : a.finalPoly = b.finalPoly) : a = b := by
  cases a
  cases b
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  rfl

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (hL : LevelsOk pk.pub C₀ L) (W : AlgWidths)
  (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR)

/-- The view of the honest prover at `c`, with the claims of the witness. -/
noncomputable abbrev viewOf :
    HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)) FriRead :=
  viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L) (viewMap pk sc Pq)
    (claimsOf wt) wt c r

include hL in
/-- **`LayReproducesP` for the concrete maps**, at the claims of the witness. -/
theorem layReproduces (hmain : MainFixed cl wt) :
    LayReproducesP C₀ (numOfRec numAt) pk
      (algHonest (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf)
      (toCRec pk) (decOf (WR := WR) C₀ numAt L) (viewMap pk sc Pq)
      (algLay pk C₀ numAt cl pre L W D) (claimsOf wt) wt := by
  intro c r
  have hop := opened_viewVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
    (claimsOf wt) L (viewMap pk sc Pq) wt hmain c r
    (honestFri (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc wt r)
    (honestFin (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc D wt r)
    (layFri pk.pub (viewOf pk C₀ numAt L sc Pq claimsOf wt c r).2.2)
    (layFin D (viewOf pk C₀ numAt L sc Pq claimsOf wt c r).2.2)
  refine algPart_ext hop rfl ?_ ?_ ?_
  · exact inputRows_reproduce pk C₀ numAt cl pre (claimsOf wt) L hL W (viewMap pk sc Pq) wt c r
      _ _ _ _ hmain
  · unfold algPartAt
    dsimp only
    simp only [algHonest, algLay, algOf] at hop ⊢
    rw [← hop, scheduleOfShape_claimsOfRun]
    refine congrArg List.toArray (List.map_congr_left fun i hi => ?_)
    have hi' : i < (pubSchedule pk.pub).length := List.mem_range.mp hi
    unfold sibVals
    refine congrArg (Array.ofFn (n := pk.pub.sys.fri.numQueries)) (funext fun t => ?_)
    exact congrArg (fun row => siblingsAt row _ _)
      (friRow_reproduce pk C₀ numAt L sc Pq (claimsOf wt) wt c r hi' t)
  · exact fin_reproduce pk C₀ numAt L sc D Pq (claimsOf wt) wt c r

end Reproduces

end Cryptix.CertiFRI.Zk.WholeProof
