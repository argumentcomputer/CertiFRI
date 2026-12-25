import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLay2

/-!
# The shifted model with a public addition to the levels

The level polynomials of the shifted model are the top polynomial `G` and the roll-ins `W_k`.
The verifier's reduced opening of round `j` may contain terms that are public: functions of the
key and of the challenges only, such as the DEEP quotients of the fixed traces. Adding such a
public polynomial `F_j` to level `j` (`F_0` to the top polynomial, `F_{k+1}` to roll-in `k`)
changes neither the randomness nor the simulation: the view map `viewMap3` is the view map
`viewMap2` at the levels `G + F_0`, `W_k + F_{k+1}`, and since the multi-arity FRI view is
additive in the levels (`friMap_add`), it is the FRI view of `(G, W)` read through a reading
`erRec3` that adds the FRI view of the public part `(F_0, F_{k+1})` (`viewMap3_eq`).

The public addition is read at the record without its folding challenges and query indices
(`noFri`): it is a function of `β`, `γ`, `α`, `ζ`, the entering sum and the batching weights.

* `friMap_add`: the multi-arity FRI view is additive;
* `viewMap3`, `erRec3`: the view map with the public addition, as a FRI view;
* `viewMap3_eq`: it is `viewMap2` at the levels plus the public addition;
* `algHonest3`: the honest engine on the levels plus the public addition; the layout of a view
  is `algLay2`;
* `layReproduces3`: **`LayReproducesP`** for the new maps.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Polynomial

variable {n w S P R WR kOpen mw mo nR q lg : ℕ}

/-! ## The public part of a record -/

section Public

/-- The record without its folding challenges and query indices. -/
def noFri (x : Rec kOpen mw mo nR q lg) : Rec kOpen mw mo nR q lg :=
  { x with beta0 := 0, betas := fun _ => 0, idx := fun _ => ⟨0, Nat.two_pow_pos _⟩ }

theorem noFri_recAt (pub : SinglePublic) (cls : ByteZk.Claims) (c : RunChal) (betas : Array Ext) :
    noFri (recAt (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (q := q) pub cls c.stark
        c.sched betas) =
      noFri (toRec kOpen mw mo nR q (pubLogMaxHeight pub) cls c) :=
  rfl

/-- The levels plus the public addition `fx`: `F_0` added to the top polynomial, `F_{k+1}` to
roll-in `k`. -/
noncomputable def addFix (fx : Rec kOpen mw mo nR q lg → ℕ → Fp3Model[X])
    (x : Rec kOpen mw mo nR q lg) (p : Fp3Model[X] × (Fin R → Fp3Model[X])) :
    Fp3Model[X] × (Fin R → Fp3Model[X]) :=
  (p.1 + fx (noFri x) 0, p.2 + fun k => fx (noFri x) (k.val + 1))

end Public

/-! ## Additivity of the FRI view -/

section Additive

variable {K : Type} [Field K]

theorem mrRescale_add (s : Fin R → K) (W₁ W₂ : Fin R → K[X]) :
    Zk.mrRescale s (W₁ + W₂) = Zk.mrRescale s W₁ + Zk.mrRescale s W₂ := by
  funext i
  unfold Zk.mrRescale
  simp only [Pi.add_apply]
  split
  · rw [add_comp]
  · rw [add_zero]

/-- **The multi-arity FRI view is additive** in the top polynomial and the roll-ins. -/
theorem friMap_add (rs : List (ℕ × K)) (c : ℕ → K) (Q : ℕ → Set K) (Pq : ℕ → Finset K)
    (s : Fin R → K) (G₁ G₂ : K[X]) (W₁ W₂ : Fin R → K[X]) :
    friMap rs c Q Pq s (G₁ + G₂) (W₁ + W₂) =
      friMap rs c Q Pq s G₁ W₁ + friMap rs c Q Pq s G₂ W₂ := by
  unfold friMap Zk.multiRollView
  rw [mrRescale_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j y
    simp only [Prod.fst_add, Pi.add_apply, Zk.mrLayer_add, eval_add]
  · funext i y
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, eval_add]
  · simp only [Prod.snd_add, Zk.mrLayer_add]

end Additive

/-! ## The view map and the honest engine -/

section Defs

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])

/-- **The reading of the FRI part with the public addition**: the FRI view of the public part
`(F_0, F_{k+1})` at the record, added to the FRI part, read through `erRec2`. It depends only on
the key and the record. -/
noncomputable def erRec3
    (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub)) :
    FriPart (recRs2 pk.pub x) (recQ pk.pub x) (Pq x) → FriRead :=
  fun F => erRec2 pk.pub Pq x (F + friMap (recRs2 pk.pub x) (recCw pk.pub x) (recQ pk.pub x)
    (Pq x) sc (addFix (R := R) fx x (0, 0)).1 (addFix (R := R) fx x (0, 0)).2)

/-- **The view map with the public addition**, as a multi-arity FRI view (`friV`) of the rounds
`recRs2`, read through `erRec3`. -/
noncomputable def viewMap3 :
    (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub)) →
      Fp3Model[X] → (Fin R → Fp3Model[X]) → FriRead :=
  friV (recRs2 pk.pub) (recCw pk.pub) (recQ pk.pub) Pq (fun _ => sc) (erRec3 pk sc Pq fx)

/-- **The view map with the public addition is `viewMap2` at the levels plus the addition.** -/
theorem viewMap3_eq
    (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub))
    (G : Fp3Model[X]) (Wf : Fin R → Fp3Model[X]) :
    viewMap3 pk sc Pq fx x G Wf =
      viewMap2 pk sc Pq x (addFix fx x (G, Wf)).1 (addFix fx x (G, Wf)).2 := by
  unfold viewMap3 viewMap2 friV erRec3 addFix
  rw [← friMap_add, zero_add, zero_add]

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

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (L : DecodeZk.Layout n w S P R) (sc : Fin R → Fp3Model) (D : ℕ)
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

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (hL : LevelsOk pk.pub C₀ L) (W : AlgWidths)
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

end Cryptix.CertiFRI.Zk.WholeProof
