import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfInputs
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoLayOpens

/-!
# The laid-out view reproduces the honest input rows

At the run challenges `c`, the rows of the input batches that the input openings read are the
same for the honest content and for the laid-out view: every row read sits at a padded query
index, whose point on the matrix's level is one of the decoded points of the record
(`exists_xs_decRec_toRec`), where the view records the values of the same polynomials
(`readRow_eq_ldeRow`). This needs the layout to put each layer at the level of the matrices it
holds (`LevelsOk`) and the record to read the first domain of the key.

* `stage1_rows`, `stage2_rows`, `quotient_rows`: the row functions agree at every read row;
* `inputRows_reproduce`: the opened input rows of the algebraic part agree.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

variable {n w S P R WR kOpen mw mo nR : ℕ} {β : Type}

/-- A row read off a view at a listed point is the row of the extension. -/
theorem readRow_eq_ldeRow' {C : HCircuit GoldilocksField Fp3Model 3 n w S P R} {ι : Type}
    {ch : HChal C WR} (logMax : ℕ) (h : Fin (R + 1)) (hg rr : ℕ) (cols : List ι)
    (f : ι → GoldilocksField[X]) (hp : ∃ ℓ, ch.xs h ℓ = rowPoint logMax (logMax - hg) rr) :
    readRow logMax h hg rr (cols.map fun i ℓ => (f i).eval (ch.xs h ℓ)) =
      ldeRow logMax hg (cols.map f) rr := by
  unfold readRow
  rw [List.map_map]
  exact readRow_eq_ldeRow (ch.xs h) logMax hg rr cols f hp

/-- The layout puts each layer at the level of the matrices it holds. -/
structure LevelsOk (pub : SinglePublic) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (L : DecodeZk.Layout n w S P R) : Prop where
  stage1 : ∀ c : Fin n, L.lvl (C₀.lay c) = pubLogMaxHeight pub - hgtOf pub 0 c
  stage2 : ∀ c : Fin n, L.lvl (C₀.lay c) = pubLogMaxHeight pub - hgtOf pub 1 c
  mask : n < ((pubLogDegrees pub).getD 1 []).length →
    L.lvl C₀.lm = pubLogMaxHeight pub - hgtOf pub 1 n
  quotient : ∀ c : Fin n, L.lvl (C₀.lay c) = pubLogMaxHeight pub - hgtOf pub 2 c
  rand : L.lvl 0 = pubLogMaxHeight pub - hgtOf pub 2 n

section Rows

variable (pub : SinglePublic) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (cls : ByteZk.Claims) (L : DecodeZk.Layout n w S P R) (hL : LevelsOk pub C₀ L)
  (V : (x : Rec kOpen mw mo nR pub.sys.fri.numQueries (pubLogMaxHeight pub)) → Fp3Model[X] →
    (Fin R → Fp3Model[X]) → β)
  (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR)
  (fri fri' : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
  (fin fin' : StarkChal → TensorSchedule Ext → Array Ext → Array Ext)

/-- The point of padded query `t` at the level of a layer is a decoded point of the record. -/
theorem exists_xs_point (h : Fin (R + 1)) (b j : ℕ)
    (hlvl : L.lvl h = pubLogMaxHeight pub - hgtOf pub b j) (t : Fin pub.sys.fri.numQueries) :
    ∃ ℓ, (decOf (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) C₀ numAt L
        (toRec kOpen mw mo nR pub.sys.fri.numQueries (pubLogMaxHeight pub) cls c)).xs h ℓ =
      rowPoint (pubLogMaxHeight pub) (pubLogMaxHeight pub - hgtOf pub b j)
        (c.indices.getD t.val 0 >>> (pubLogMaxHeight pub - hgtOf pub b j)) := by
  rw [rowPoint_shift, ← hlvl]
  exact exists_xs_decRec_toRec WR L cls c h t
theorem flat3_eq_map {m : ℕ} {α : Type} (g : Fin m × Fin 3 → α) :
    flat3 (fun p k => g (p, k)) = (flat3 fun p k => (p, k)).map g := by
  simp only [flat3, List.map_flatMap, List.map_map, Function.comp_def]

/-- `readRow_eq_ldeRow'` for item-major coordinate lists. -/
theorem readRow_flat3 {C : HCircuit GoldilocksField Fp3Model 3 n w S P R} {m : ℕ}
    {ch : HChal C WR} (logMax : ℕ) (h : Fin (R + 1)) (hg rr : ℕ)
    (f : Fin m → Fin 3 → GoldilocksField[X])
    (hp : ∃ ℓ, ch.xs h ℓ = rowPoint logMax (logMax - hg) rr) :
    readRow logMax h hg rr (flat3 fun p k ℓ => (f p k).eval (ch.xs h ℓ)) =
      ldeRow logMax hg (flat3 f) rr := by
  calc readRow logMax h hg rr (flat3 fun p k ℓ => (f p k).eval (ch.xs h ℓ))
      = readRow logMax h hg rr ((flat3 fun p k => (p, k)).map
          fun pk ℓ => (f pk.1 pk.2).eval (ch.xs h ℓ)) := by rw [← flat3_eq_map]
    _ = ldeRow logMax hg ((flat3 fun p k => (p, k)).map fun pk => f pk.1 pk.2) rr :=
        readRow_eq_ldeRow' logMax h hg rr _ _ hp
    _ = ldeRow logMax hg (flat3 f) rr := by rw [← flat3_eq_map]

include hL in
theorem stage1_rows (hmain : MainFixed cl wt) (j : ℕ) (t : Fin pub.sys.fri.numQueries) :
    (honestVals C₀ numAt cl (pubLogMaxHeight pub) (hgtOf pub) pre cls wt r fri fin).stage1 j
        (c.indices.getD t.val 0 >>> (pubLogMaxHeight pub - hgtOf pub 0 j)) =
      (viewVals cl (pubLogMaxHeight pub) (hgtOf pub) pre
        (viewAtP C₀ (numOfRec numAt)
          (toRec kOpen mw mo nR pub.sys.fri.numQueries (pubLogMaxHeight pub))
          (decOf (WR := WR) C₀ numAt L) V cls wt c r) fri' fin').stage1 j
        (c.indices.getD t.val 0 >>> (pubLogMaxHeight pub - hgtOf pub 0 j)) := by
  by_cases hj : j < n
  · simp only [honestVals, viewVals, hj, ↓reduceDIte]
    refine Eq.trans ?_ (readRow_eq_ldeRow' (pubLogMaxHeight pub) (C₀.lay ⟨j, hj⟩)
      (hgtOf pub 0 j) _ (cl ⟨j, hj⟩).main (fun i => xCols C₀ (witAt wt c).1 r.1 ⟨j, hj⟩ i)
      (exists_xs_point pub C₀ numAt cls L c _ 0 j (hL.stage1 ⟨j, hj⟩) t)).symm
    unfold mainPolys
    congr 1
    refine List.map_congr_left fun i hi => ?_
    simp only [xCols, cols, witAt]
    rw [hmain (GoldilocksExt3.toModel c.stark.beta) (GoldilocksExt3.toModel c.stark.gamma)
      ⟨j, hj⟩ i hi]
  · simp [honestVals, viewVals, hj, ldeRow]

include hL in
theorem stage2_rows (j : ℕ) (hjl : j < ((pubLogDegrees pub).getD 1 []).length)
    (t : Fin pub.sys.fri.numQueries) :
    (honestVals C₀ numAt cl (pubLogMaxHeight pub) (hgtOf pub) pre cls wt r fri fin).stage2
        c.stark.beta c.stark.gamma j
        (c.indices.getD t.val 0 >>> (pubLogMaxHeight pub - hgtOf pub 1 j)) =
      (viewVals cl (pubLogMaxHeight pub) (hgtOf pub) pre
        (viewAtP C₀ (numOfRec numAt)
          (toRec kOpen mw mo nR pub.sys.fri.numQueries (pubLogMaxHeight pub))
          (decOf (WR := WR) C₀ numAt L) V cls wt c r) fri' fin').stage2 c.stark.beta c.stark.gamma j
        (c.indices.getD t.val 0 >>> (pubLogMaxHeight pub - hgtOf pub 1 j)) := by
  by_cases hj : j < n
  · simp only [honestVals, viewVals, hj, ↓reduceDIte]
    exact (readRow_eq_ldeRow' (pubLogMaxHeight pub) (C₀.lay ⟨j, hj⟩)
      (hgtOf pub 1 j) _ (cl ⟨j, hj⟩).stage2 (fun i => xCols C₀ (witAt wt c).1 r.1 ⟨j, hj⟩ i)
      (exists_xs_point pub C₀ numAt cls L c _ 1 j (hL.stage2 ⟨j, hj⟩) t)).symm
  · by_cases hn : j = n
    · simp only [honestVals, viewVals, hn, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
      exact (readRow_flat3 (pubLogMaxHeight pub) C₀.lm (hgtOf pub 1 n) _
        (fun p k => xMasks (C := C₀) r.1 p k)
        (exists_xs_point (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pub C₀
          numAt cls L c _ 1 n (hL.mask (hn ▸ hjl)) t)).symm
    · simp [honestVals, viewVals, hj, hn, ldeRow]

include hL in
theorem quotient_rows (j : ℕ) (t : Fin pub.sys.fri.numQueries) :
    (honestVals C₀ numAt cl (pubLogMaxHeight pub) (hgtOf pub) pre cls wt r fri fin).quotient
        c.stark.beta c.stark.gamma c.stark.alpha j
        (c.indices.getD t.val 0 >>> (pubLogMaxHeight pub - hgtOf pub 2 j)) =
      (viewVals cl (pubLogMaxHeight pub) (hgtOf pub) pre
        (viewAtP C₀ (numOfRec numAt)
          (toRec kOpen mw mo nR pub.sys.fri.numQueries (pubLogMaxHeight pub))
          (decOf (WR := WR) C₀ numAt L) V cls wt c r) fri' fin').quotient
        c.stark.beta c.stark.gamma c.stark.alpha j
        (c.indices.getD t.val 0 >>> (pubLogMaxHeight pub - hgtOf pub 2 j)) := by
  by_cases hj : j < n
  · simp only [honestVals, viewVals, hj, ↓reduceDIte]
    exact (readRow_flat3 (pubLogMaxHeight pub) (C₀.lay ⟨j, hj⟩) (hgtOf pub 2 j) _
      (fun s k => xSlices (circOf C₀ (numOfRec numAt)
        (toRec kOpen mw mo nR pub.sys.fri.numQueries (pubLogMaxHeight pub) cls c))
        (witAt wt c).1 (witAt wt c).2 r.1 ⟨j, hj⟩ (s, k))
      (exists_xs_point (WR := WR) pub C₀ numAt cls L c _ 2 j (hL.quotient ⟨j, hj⟩) t)).symm
  · by_cases hn : j = n
    · simp only [honestVals, viewVals, hn, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
      exact (readRow_eq_ldeRow' (pubLogMaxHeight pub) 0 (hgtOf pub 2 n) _
        (List.finRange WR) (fun i => polyOfFin (r.2 i))
        (exists_xs_point (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pub C₀
          numAt cls L c _ 2 n hL.rand t)).symm
    · simp [honestVals, viewVals, hj, hn, ldeRow]
end Rows

section Assemble

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (cls : ByteZk.Claims) (L : DecodeZk.Layout n w S P R) (hL : LevelsOk pk.pub C₀ L)
  (W : AlgWidths)
  (V : (x : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub)) →
    Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
  (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR)
  (fri fri' : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
  (fin fin' : StarkChal → TensorSchedule Ext → Array Ext → Array Ext)

include hL in
/-- **The laid-out view reproduces the honest input rows.** -/
theorem inputRows_reproduce (hmain : MainFixed cl wt) :
    (algPartAt pk (algOf pk.pub W (honestVals C₀ numAt cl (pubLogMaxHeight pk.pub)
        (hgtOf pk.pub) pre cls wt r fri fin)) c).inputRows =
      (algPartAt pk (algOf pk.pub W (viewVals cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
        (viewAtP C₀ (numOfRec numAt)
          (toRec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub))
          (decOf (WR := WR) C₀ numAt L) V cls wt c r) fri' fin')) c).inputRows := by
  have hop := opened_viewVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre cls L V
    wt hmain c r fri fin fri' fin'
  have hLs := logMaxHeight_claimsOfRun pk.pub (srAt c)
    ((honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre cls wt r fri
      fin).opened c.stark)
  unfold algPartAt
  dsimp only
  simp only [algOf] at hLs ⊢
  rw [← hop]
  unfold inputMats
  simp only [List.map_append, List.map_cons, List.map_nil]
  congr 3
  · exact inputRows_layBatch_congr pk.pub 0 _ _ _ _ _ _ hLs fun j _ t =>
      stage1_rows pk.pub C₀ numAt cl pre cls L hL V wt c r fri fri' fin fin' hmain j t
  · congr 1
    · exact inputRows_layBatch_congr pk.pub 1 _ _ _ _ _ _ hLs fun j hjl t =>
        stage2_rows pk.pub C₀ numAt cl pre cls L hL V wt c r fri fri' fin fin' j hjl t
    · congr 1
      exact inputRows_layBatch_congr pk.pub 2 _ _ _ _ _ _ hLs fun j _ t =>
        quotient_rows pk.pub C₀ numAt cl pre cls L hL V wt c r fri fri' fin fin' j t

end Assemble

end Cryptix.CertiFRI.Zk.WholeProof
