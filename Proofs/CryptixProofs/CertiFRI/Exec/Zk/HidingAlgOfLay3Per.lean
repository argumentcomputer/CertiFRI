import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLay3
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLay2Per

/-!
# The shifted model with a public addition to the levels, per-circuit widths

`HidingAlgOfLay3.lean` for the model `HCircuitPer`: the honest engine `algHonest3` folds the top
polynomial and the roll-ins plus a public addition `fx` (`topOf3`, `layerOf3`); the view map with
the public addition `viewMap3`, its reading `erRec3` and the public part `addFix` do not read the
circuit and are shared. The layout of a view is `algLay2`.

* `layReproduces3`: **`LayReproducesP`** for the maps with the public addition.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeightsPer
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR q lg : ℕ}

/-! ## The view map and the honest engine -/

section Defs

variable (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZkPer.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])

/-- The top polynomial and the roll-ins plus the public addition, at the record `x`. -/
noncomputable def topOf3 (wt : WitBG n w P) (r : Rand C₀ WR)
    (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub)) :
    Fp3Model[X] × (Fin R → Fp3Model[X]) :=
  addFix fx x (topOf pk.pub C₀ numAt L wt r x)

/-- Layer `i` of the shifted model with the public addition at the record `x`. -/
noncomputable def layerOf3 (wt : WitBG n w P) (r : Rand C₀ WR)
    (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub)) (i : ℕ) :
    Fp3Model[X] :=
  Zk.mrLayer (recRs2 pk.pub x) (recCw pk.pub x)
    (Zk.mrRescale sc (topOf3 pk C₀ numAt L fx wt r x).2) (topOf3 pk C₀ numAt L fx wt r x).1 i

/-- The honest codeword of round `i`, row `rr`, with the public addition. -/
noncomputable def honestFri3 (cls : ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) :
    StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext :=
  fun ch sched betas i rr => ((List.range (2 ^ arityAt pk.pub i)).map fun s =>
    eOf ((layerOf3 pk C₀ numAt L sc fx wt r (recAt pk.pub cls ch sched betas) i).eval
      (algebraMap GoldilocksField Fp3Model (friPt pk.pub i (rr * 2 ^ arityAt pk.pub i + s)))))
    |>.toArray

/-- The honest final polynomial with the public addition: the last layer composed with
`t_R · X`, by its first `D` coefficients. -/
noncomputable def honestFin3 (cls : ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) :
    StarkChal → TensorSchedule Ext → Array Ext → Array Ext :=
  fun ch sched betas => ((List.range D).map fun k =>
    eOf (((layerOf3 pk C₀ numAt L sc fx wt r (recAt pk.pub cls ch sched betas)
      (pubSchedule pk.pub).length).comp (C (finT pk.pub) * X)).coeff k)).toArray

/-- **The honest engine with the public addition** on the layout of the key. -/
noncomputable def algHonest3 (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P)
    (r : Rand C₀ WR) : HidingAlg :=
  algOf pk.pub W (honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
    (claimsOf wt) wt r (honestFri3 pk C₀ numAt L sc fx (claimsOf wt) wt r)
    (honestFin3 pk C₀ numAt L sc D fx (claimsOf wt) wt r))

/-- The view of the honest prover at `c` under the view map with the public addition. -/
noncomputable abbrev viewOf3 (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P)
    (c : RunChal) (r : Rand C₀ WR) :
    HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)) FriRead :=
  viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L) (viewMap3 pk sc Pq fx)
    (claimsOf wt) wt c r

end Defs

/-! ## The layers, the rounds and the final polynomial -/

section Rounds

variable (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (L : DecodeZkPer.Layout n w S P R) (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])
  (cls : ByteZk.Claims) (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR)

theorem topOf3_recAt (betas : Array Ext) :
    topOf3 pk C₀ numAt L fx wt r (recAt pk.pub cls c.stark c.sched betas) =
      topOf3 pk C₀ numAt L fx wt r (toCRec pk cls c) := by
  unfold topOf3 addFix
  rw [topOf_recAt, noFri_recAt]

/-- Layer `i` at the folding challenges before round `i` is layer `i` at the run. -/
theorem layerOf3_betasBefore (i : ℕ) :
    layerOf3 pk C₀ numAt L sc fx wt r (recAt pk.pub cls c.stark c.sched (betasBefore c.betas i))
        i =
      layerOf3 pk C₀ numAt L sc fx wt r (toCRec pk cls c) i := by
  unfold layerOf3
  rw [topOf3_recAt]
  refine mrLayer_congr_prefix _ _ _ _ _ _ i fun j hj => ?_
  have hb : recBeta (recAt (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := pk.pub.sys.fri.numQueries) pk.pub cls c.stark c.sched (betasBefore c.betas i)) j =
      recBeta (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c) j := by
    unfold recBeta
    split
    · show GoldilocksExt3.toModel ((betasBefore c.betas i).getD j 0) =
        GoldilocksExt3.toModel (c.betas.getD j 0)
      rw [getD_betasBefore _ hj]
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [Zk.mrArity, recRs2_getD, hb]
  · simp only [Zk.mrChal, recRs2_getD, hb]
  · simp only [recCw, hb]

theorem layerOf3_recAt_betas (j : ℕ) :
    layerOf3 pk C₀ numAt L sc fx wt r (recAt pk.pub cls c.stark c.sched c.betas) j =
      layerOf3 pk C₀ numAt L sc fx wt r (toCRec pk cls c) j := by
  unfold layerOf3
  rw [topOf3_recAt]
  rfl

/-- The FRI part of the view is `viewMap2` at the levels plus the public addition. -/
theorem viewAtP3_fri :
    (viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L)
      (viewMap3 pk sc Pq fx) cls wt c r).2.2 =
      viewMap2 pk sc Pq (toCRec pk cls c)
        (topOf3 pk C₀ numAt L fx wt r (toCRec pk cls c)).1
        (topOf3 pk C₀ numAt L fx wt r (toCRec pk cls c)).2 := by
  simp only [viewAtP, realView]
  rw [viewMap3_eq]
  rfl

/-- **The laid-out codeword of round `i` has the honest rows at the rows the queries read.** -/
theorem friRow_reproduce3 {i : ℕ} (hi : i < (pubSchedule pk.pub).length)
    (t : Fin pk.pub.sys.fri.numQueries) :
    honestFri3 pk C₀ numAt L sc fx cls wt r c.stark c.sched (betasBefore c.betas i) i
        (friRow pk.pub i (c.indices.getD t.val 0)) =
      layFri pk.pub (viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L)
          (viewMap3 pk sc Pq fx) cls wt c r).2.2 c.stark c.sched (betasBefore c.betas i) i
        (friRow pk.pub i (c.indices.getD t.val 0)) := by
  unfold honestFri3 layFri
  congr 1
  refine List.map_congr_left fun s hs => congrArg eOf ?_
  rw [layerOf3_betasBefore, viewAtP3_fri]
  have hlen : i < (recRs2 pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      pk cls c)).length := by
    rw [length_recRs2]
    exact hi
  have hmem : algebraMap GoldilocksField Fp3Model (friPt pk.pub i
      (friRow pk.pub i (c.indices.getD t.val 0) * 2 ^ arityAt pk.pub i + s)) ∈
      recQ pk.pub (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c) i :=
    mem_recQ_toRec pk.pub cls c hi t (List.mem_range.mp hs)
  simp only [viewMap2, friV, erRec2, hlen, ↓reduceDIte]
  rw [readQ_mem _ hmem]
  rfl

/-- **The laid-out final polynomial is the honest one.** -/
theorem fin_reproduce3 :
    honestFin3 pk C₀ numAt L sc D fx cls wt r c.stark c.sched c.betas =
      layFin2 pk.pub D (viewAtP C₀ (numOfRec numAt) (toCRec pk) (decOf (WR := WR) C₀ numAt L)
          (viewMap3 pk sc Pq fx) cls wt c r).2.2 c.stark c.sched c.betas := by
  unfold honestFin3 layFin2
  rw [layerOf3_recAt_betas, viewAtP3_fri]
  have hl : (pubSchedule pk.pub).length = (recRs2 pk.pub
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)).length :=
    (length_recRs2 _ _).symm
  rw [hl]
  rfl

end Rounds

/-! ## `LayReproducesP` -/

section Reproduces

variable (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZkPer.Layout n w S P R) (hL : LevelsOk pk.pub C₀ L) (W : AlgWidths)
  (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P)

include hL in
/-- **`LayReproducesP` for the maps with the public addition**, at the claims of the witness:
the honest engine `algHonest3`, the view map `viewMap3`, the layout `algLay2`. -/
theorem layReproduces3 (hmain : MainFixed cl wt) :
    LayReproducesP C₀ (numOfRec numAt) pk
      (algHonest3 pk C₀ numAt cl pre L W sc D fx claimsOf)
      (toCRec pk) (decOf (WR := WR) C₀ numAt L) (viewMap3 pk sc Pq fx)
      (algLay2 pk C₀ numAt cl pre L W D) (claimsOf wt) wt := by
  intro c r
  have hop := opened_viewVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
    (claimsOf wt) L (viewMap3 pk sc Pq fx) wt hmain c r
    (honestFri3 pk C₀ numAt L sc fx (claimsOf wt) wt r)
    (honestFin3 pk C₀ numAt L sc D fx (claimsOf wt) wt r)
    (layFri pk.pub (viewOf3 pk C₀ numAt L sc Pq fx claimsOf wt c r).2.2)
    (layFin2 pk.pub D (viewOf3 pk C₀ numAt L sc Pq fx claimsOf wt c r).2.2)
  refine algPart_ext hop rfl ?_ ?_ ?_
  · exact inputRows_reproduce pk C₀ numAt cl pre (claimsOf wt) L hL W (viewMap3 pk sc Pq fx) wt
      c r _ _ _ _ hmain
  · unfold algPartAt
    dsimp only
    simp only [algHonest3, algLay2, algOf] at hop ⊢
    rw [← hop, scheduleOfShape_claimsOfRun]
    refine congrArg List.toArray (List.map_congr_left fun i hi => ?_)
    have hi' : i < (pubSchedule pk.pub).length := List.mem_range.mp hi
    unfold sibVals
    refine congrArg (Array.ofFn (n := pk.pub.sys.fri.numQueries)) (funext fun t => ?_)
    exact congrArg (fun row => siblingsAt row _ _)
      (friRow_reproduce3 pk C₀ numAt L sc Pq fx (claimsOf wt) wt c r hi' t)
  · exact fin_reproduce3 pk C₀ numAt L sc D Pq fx (claimsOf wt) wt c r

end Reproduces

end Cryptix.CertiFRI.Zk.WholeProofPer
