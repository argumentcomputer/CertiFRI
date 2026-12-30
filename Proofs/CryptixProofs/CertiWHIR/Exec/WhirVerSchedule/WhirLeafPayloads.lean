import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.WhirPhase3bc

/-!
# WHIR Phases 3d & 3e Leaf Hashing (`WhirLeafHash`)

Proves exact payload decoding, column batching, multi-block `BLAKE2b-512` leaf hashing, and
FSM Hoare specs for:
1. `r0PayloadOfCols` (`1,280 B = 20 × 8 × 8 B`):
   - `decodeBaseColsLeaf_r0Payload`: `decodeBaseColsLeaf (r0PayloadOfCols cols) 20 8 = some cols`,
   - `combineBaseColsLeaf_eq`: exact match to the `20`-column `batchGamma` linear combination,
   - `phase3d_r0Leaf_spec` (`pcs.phase3d + 27 → pcs.phase3f`, `r = 0`): `10`-block streaming
     `BLAKE2b-512` (`domId = 3 = .whirLeaf`) + `opMrkLeafR0Even`/`Odd` + `opMHorner`!
2. `rposPayloadOfVals` (`320 B = 8 × 40 B`):
   - `decodeExt5Leaf_rposPayload`: `decodeExt5Leaf (rposPayloadOfVals vals) 8 = some vals`,
   - `phase3e_rposLeaf_spec` (`pcs.phase3e → pcs.phase3f`, `r > 0`): `3`-block streaming
     `BLAKE2b-512` (`128 + 128 + 64 B` with zero padding) + `r1_upk_loop` into `cosetBuf[0..7]`!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

section LeafPayloads

/-- Convert a `Goldilocks` element's canonical `.toNat.toUInt64` back to `.val`. -/
theorem gl_toNat_toUInt64 (x : Goldilocks) : x.toNat.toUInt64 = x.val := by
  simp [Goldilocks.toNat]

/-- `TwoCursor.getU64LE` agrees with `LittleEndian.word64` whenever `off + 8 ≤ bs.size`. -/
theorem getU64LE_eq_word64 {bs : ByteArray} {off : Nat} (hoff : off + 8 ≤ bs.size) :
    TwoCursor.getU64LE bs off = LittleEndian.word64 bs off := by
  unfold TwoCursor.getU64LE LittleEndian.word64 LittleEndian.byteOrZero
  simp only [show off < bs.size by omega, show off + 1 < bs.size by omega,
    show off + 2 < bs.size by omega, show off + 3 < bs.size by omega,
    show off + 4 < bs.size by omega, show off + 5 < bs.size by omega,
    show off + 6 < bs.size by omega, show off + 7 < bs.size by omega, ↓reduceDIte]

private theorem forIn_id_stdRange_eq_range' {α : Type} (n : Nat) (init : α)
    (f : Nat → α → Id (ForInStep α)) :
    forIn (m := Id) [0:n] init f = forIn (m := Id) (List.range' 0 n 1) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([0:n] : Std.Legacy.Range).size = n := by
    change (n - 0 + 1 - 1) / 1 = n; omega
  rw [hsz]

private theorem forIn_id_range'_shift {α : Type} (step : α → α) :
    ∀ (k start : Nat) (init : α),
      forIn (m := Id) (List.range' start k 1) init (fun _ st => pure (.yield (step st))) =
      forIn (m := Id) (List.range' 0 k 1) init (fun _ st => pure (.yield (step st)))
  | 0, _, _ => rfl
  | k + 1, start, init => by
    simp only [List.range'_succ, List.forIn_cons, pure_bind]
    exact (forIn_id_range'_shift step k (start + 1) (step init)).trans
      (forIn_id_range'_shift step k 1 (step init)).symm

private theorem forIn_id_range'_shift_idx {α : Type} (f g : Nat → α → α) :
    ∀ (k start : Nat) (init : α),
      (∀ j, f (start + 1 + j) = g (start + j)) →
      forIn (m := Id) (List.range' (start + 1) k 1) init (fun i st => pure (.yield (f i st))) =
      forIn (m := Id) (List.range' start k 1) init (fun i st => pure (.yield (g i st)))
  | 0, _, _, _ => rfl
  | k + 1, start, init, hfg => by
    simp only [List.range'_succ, List.forIn_cons, pure_bind]
    rw [show f (start + 1) = g start from by simpa using hfg 0]
    exact forIn_id_range'_shift_idx f g k (start + 1) (g start init) (fun j => by
      rw [show start + 1 + 1 + j = start + 1 + (j + 1) by omega,
          show start + 1 + j = start + (j + 1) by omega]
      exact hfg (j + 1))

/-- Canonical `160`-word (`1,280 B`) round-0 leaf word stream for `20` columns × `8` lanes. -/
def r0WordsOfCols (cols : Array (Array Goldilocks)) : List UInt64 :=
  (List.range 20).flatMap fun c => (List.range 8).map fun u => ((cols[c]!)[u]!).val

/-- Canonical `1,280 B` round-0 leaf payload for `20` columns × `8` lanes. -/
def r0PayloadOfCols (cols : Array (Array Goldilocks)) : ByteArray :=
  pushWords64 (r0WordsOfCols cols)

theorem r0WordsOfCols_length (cols : Array (Array Goldilocks)) :
    (r0WordsOfCols cols).length = 160 := by
  unfold r0WordsOfCols
  rw [List.length_flatMap]
  have hmap : ((List.range 20).map fun c => ((List.range 8).map fun u => ((cols[c]!)[u]!).val).length) =
      List.replicate 20 8 := by
    apply List.ext_getElem
    · simp
    · intro i hi _; simp
  rw [hmap, List.sum_replicate]; rfl

theorem r0PayloadOfCols_size (cols : Array (Array Goldilocks)) :
    (r0PayloadOfCols cols).size = 1280 := by
  unfold r0PayloadOfCols
  rw [pushWords64_size, r0WordsOfCols_length]

theorem r0WordsOfCols_getD (cols : Array (Array Goldilocks)) {c u : Nat} (hc : c < 20) (hu : u < 8) :
    (r0WordsOfCols cols).getD (8 * c + u) 0 = ((cols[c]!)[u]!).val := by
  have hgen : ∀ (n c0 u0 : Nat) (f : Nat → Nat → UInt64),
      c0 < n → u0 < 8 →
      ((List.range n).flatMap fun c => (List.range 8).map fun u => f c u).getD (8 * c0 + u0) 0 =
        f c0 u0 := by
    intro n; induction n with
    | zero => intro _ _ _ h; omega
    | succ k ih =>
      intro c0 u0 f hc0 hu0
      rw [List.range_succ (n := k), List.flatMap_append, List.flatMap_singleton]
      have hlenPre : ((List.range k).flatMap fun c => (List.range 8).map fun u => f c u).length = 8 * k := by
        rw [List.length_flatMap]
        have hm : ((List.range k).map fun c => ((List.range 8).map fun u => f c u).length) = List.replicate k 8 := by
          apply List.ext_getElem <;> simp
        rw [hm, List.sum_replicate]; simp [Nat.mul_comm]
      by_cases hlt : c0 < k
      · have hidx : 8 * c0 + u0 < ((List.range k).flatMap fun c => (List.range 8).map fun u => f c u).length := by omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left hidx, ← List.getD_eq_getElem _ 0 hidx]
        exact ih c0 u0 f hlt hu0
      · have hceq : c0 = k := by omega
        subst hceq
        have hlenPost : ((List.range 8).map fun u => f c0 u).length = 8 := by simp
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlenPre, hlenPost]; omega),
          List.getElem_append_right (by omega)]
        simp [hlenPre, show 8 * c0 + u0 - 8 * c0 = u0 by omega]
  exact hgen 20 c u (fun c u => ((cols[c]!)[u]!).val) hc hu

/-- Symbolic helper for `decodeBaseColsLeaf`: keeps `numCols` and `lanes` abstract so the
Lean kernel never unrolls `forIn [0:numCols]` / `forIn [0:lanes]`! -/
private theorem decodeBaseColsLeaf_eq (numCols lanes : Nat) (bs : ByteArray)
    (cols : Array (Array Goldilocks))
    (hbsSz : bs.size = numCols * lanes * 8)
    (hsz : cols.size = numCols)
    (hcol : ∀ c (hc : c < numCols), (cols[c]'(by omega)).size = lanes)
    (hbsW : ∀ c (hc : c < numCols) u (hu : u < lanes),
      TwoCursor.getU64LE bs (8 * (lanes * c + u)) =
        ((cols[c]'(by omega))[u]'(by have := hcol c hc; omega)).val) :
    decodeBaseColsLeaf bs numCols lanes = some cols := by
  unfold decodeBaseColsLeaf
  rw [hbsSz]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  let innerStep : Nat → Nat × Array Goldilocks → Option (ForInStep (Nat × Array Goldilocks)) :=
    fun _ st =>
      match Goldilocks.ofCanonical? (TwoCursor.getU64LE bs st.1) with
      | some x => pure (ForInStep.yield (st.1 + 8, st.2.push x))
      | none => do failure; pure (ForInStep.yield (st.1, st.2))
  have hinner : ∀ (c : Nat) (hc : c < numCols) (rem : Nat) (hrem : rem ≤ lanes)
      (colAcc : Array Goldilocks) (haSz : colAcc.size = lanes - rem),
      (∀ u (hu : u < lanes - rem), colAcc[u]'(by omega) = (cols[c]'(by omega))[u]'(by have := hcol c hc; omega)) →
      forIn (m := Option) [0:rem] (8 * (lanes * c + (lanes - rem)), colAcc) innerStep =
        some (8 * (lanes * (c + 1)), cols[c]'(by omega)) := by
    intro c hc rem; induction rem with
    | zero =>
      intro _ colAcc haSz haEq
      rw [forIn_stdRange_eq_range', List.range'_zero, List.forIn_nil]
      congr 1; apply Prod.ext
      · dsimp only; rw [Nat.sub_zero]; ring
      · dsimp only; apply Array.ext
        · rw [haSz, Nat.sub_zero, hcol c hc]
        · intro u hu _; exact haEq u (by omega)
    | succ r ih =>
      intro hrle colAcc haSz haEq
      set u0 : Nat := lanes - (r + 1)
      have hu0Lt : u0 < lanes := by omega
      have hget : TwoCursor.getU64LE bs (8 * (lanes * c + u0)) =
          ((cols[c]'(by omega))[u0]'(by have := hcol c hc; omega)).val :=
        hbsW c hc u0 hu0Lt
      set x0 : Goldilocks := (cols[c]'(by omega))[u0]'(by have := hcol c hc; omega)
      have hcan : Goldilocks.ofCanonical? (TwoCursor.getU64LE bs (8 * (lanes * c + u0))) = some x0 := by
        rw [hget]; unfold Goldilocks.ofCanonical?; simp [x0.canonical]
      rw [forIn_stdRange_eq_range', List.range'_succ, List.forIn_cons]
      dsimp only [innerStep]; rw [hcan, option_pure_bind]; dsimp only
      rw [forIn_range'_shift (fun st => innerStep 0 st) r 1, ← forIn_stdRange_eq_range']
      have hstepOff : 8 * (lanes * c + u0) + 8 = 8 * (lanes * c + (lanes - r)) := by omega
      rw [hstepOff]
      exact ih (by omega) (colAcc.push x0) (by rw [Array.size_push, haSz]; omega) (fun u hu => by
        by_cases heq : u = u0
        · subst heq; simp [Array.getElem_push, haSz, x0]
        · rw [Array.getElem_push_lt (by omega)]; exact haEq u (by omega))
  let outerStep : Nat → Array (Array Goldilocks) × Nat → Option (ForInStep (Array (Array Goldilocks) × Nat)) :=
    fun _ st => do
      let (off', col) ← forIn (m := Option) [0:lanes] (st.2, Array.mkEmpty lanes) innerStep
      pure (ForInStep.yield (st.1.push col, off'))
  have houter : ∀ (rem : Nat) (hrem : rem ≤ numCols) (colsAcc : Array (Array Goldilocks))
      (haSz : colsAcc.size = numCols - rem),
      (∀ c (hc : c < numCols - rem), colsAcc[c]'(by omega) = cols[c]'(by omega)) →
      forIn (m := Option) [0:rem] (colsAcc, 8 * (lanes * (numCols - rem))) outerStep =
        some (cols, 8 * (lanes * numCols)) := by
    intro rem; induction rem with
    | zero =>
      intro _ colsAcc haSz haEq
      rw [forIn_stdRange_eq_range', List.range'_zero, List.forIn_nil]
      congr 1; apply Prod.ext
      · dsimp only; apply Array.ext
        · rw [haSz, Nat.sub_zero, hsz]
        · intro c hc _; exact haEq c (by omega)
      · dsimp only; rw [Nat.sub_zero]
    | succ r ih =>
      intro hrle colsAcc haSz haEq
      set c0 : Nat := numCols - (r + 1)
      have hc0Lt : c0 < numCols := by omega
      have hin := hinner c0 hc0Lt lanes (le_refl _) (Array.mkEmpty lanes) (by simp) (fun _ hu => by omega)
      rw [Nat.sub_self, Nat.add_zero] at hin
      rw [forIn_stdRange_eq_range', List.range'_succ, List.forIn_cons]
      dsimp only [outerStep]; rw [hin, option_bind_some, option_pure_bind]; dsimp only
      rw [forIn_range'_shift (fun st => outerStep 0 st) r 1, ← forIn_stdRange_eq_range']
      rw [show c0 + 1 = numCols - r by omega]
      exact ih (by omega) (colsAcc.push (cols[c0]'(by omega)))
        (by rw [Array.size_push, haSz]; omega) (fun c hc => by
          by_cases heq : c = c0
          · subst heq; simp [Array.getElem_push, haSz]
          · rw [Array.getElem_push_lt (by omega)]; exact haEq c (by omega))
  have h0 := houter numCols (le_refl _) (Array.mkEmpty numCols) (by simp) (fun _ hc => by omega)
  simp only [Nat.sub_self, Nat.mul_zero] at h0
  change (forIn (m := Option) [0:numCols] (Array.mkEmpty numCols, 0) outerStep >>= fun s => some s.1) = some cols
  rw [h0, option_bind_some]

/-- `decodeBaseColsLeaf (r0PayloadOfCols cols) 20 8 = some cols` for any `20 × 8` base-field columns! -/
theorem decodeBaseColsLeaf_r0Payload {cols : Array (Array Goldilocks)}
    (hsz : cols.size = 20) (hcol : ∀ c (hc : c < 20), (cols[c]'(by omega)).size = 8) :
    decodeBaseColsLeaf (r0PayloadOfCols cols) 20 8 = some cols :=
  decodeBaseColsLeaf_eq 20 8 (r0PayloadOfCols cols) cols (r0PayloadOfCols_size cols) hsz hcol
    (fun c hc u hu => by
      rw [getU64LE_eq_word64 (by rw [r0PayloadOfCols_size]; omega)]
      unfold r0PayloadOfCols
      rw [word64_pushWords64_at, r0WordsOfCols_getD cols hc hu,
        getElem!_pos cols c (by omega), getElem!_pos (cols[c]'(by omega)) u (by have := hcol c hc; omega)])

/-- Exact power helper for `powersExt5 g n`. -/
def powExt5 (g : GoldilocksExt5) : Nat → GoldilocksExt5
  | 0 => GoldilocksExt5.one
  | n + 1 => (powExt5 g n).mul g

theorem powExt5_succ_comm (g : GoldilocksExt5) (n : Nat) :
    g.mul (powExt5 g n) = powExt5 g (n + 1) := by
  dsimp only [powExt5]; apply toModel_injective; simp only [ext5_toModel_mul]; ring

theorem powersExt5_spec (g : GoldilocksExt5) (n : Nat) :
    (powersExt5 g n).size = n ∧
    ∀ i (_ : i < n) (hi' : i < (powersExt5 g n).size),
      (powersExt5 g n)[i]'hi' = powExt5 g i := by
  have hgen : ∀ (rem : Nat) (hrem : rem ≤ n) (acc : Array GoldilocksExt5) (haSz : acc.size = n - rem),
      (∀ i (hi : i < n - rem), acc[i]'(by omega) = powExt5 g i) →
      let r := Id.run (forIn (m := Id) [0:rem] (acc, powExt5 g (n - rem))
        (fun _ st => pure (.yield (st.1.push st.2, st.2.mul g))))
      r.1.size = n ∧ ∀ i (hi : i < n) (hi' : i < r.1.size), r.1[i]'hi' = powExt5 g i := by
    intro rem; induction rem with
    | zero =>
      intro _ acc haSz haEq
      rw [forIn_id_stdRange_eq_range', List.range'_zero, List.forIn_nil]
      exact ⟨by simpa using haSz, fun i hi _ => haEq i (by omega)⟩
    | succ r ih =>
      intro hrle acc haSz haEq
      set i0 : Nat := n - (r + 1)
      have hstep :
          forIn (m := Id) [0:r + 1] (acc, powExt5 g i0)
            (fun _ st => pure (.yield (st.1.push st.2, st.2.mul g))) =
          forIn (m := Id) [0:r] (acc.push (powExt5 g i0), powExt5 g (n - r))
            (fun _ st => pure (.yield (st.1.push st.2, st.2.mul g))) := by
        rw [forIn_id_stdRange_eq_range', List.range'_succ, List.forIn_cons]
        simp only [pure_bind, Nat.zero_add]
        rw [forIn_id_range'_shift
          (fun (st : Array GoldilocksExt5 × GoldilocksExt5) => (st.1.push st.2, st.2.mul g))
          r 1 (acc.push (powExt5 g i0), (powExt5 g i0).mul g), ← forIn_id_stdRange_eq_range']
        rw [show (powExt5 g i0).mul g = powExt5 g (n - r) from by rw [show n - r = i0 + 1 by omega]; rfl]
      dsimp only
      rw [hstep]
      exact ih (by omega) (acc.push (powExt5 g i0)) (by rw [Array.size_push, haSz]; omega) (fun i hi => by
        by_cases heq : i = i0
        · subst heq; simp [Array.getElem_push, haSz]
        · rw [Array.getElem_push_lt (by omega)]; exact haEq i (by omega))
  unfold powersExt5
  have h0 := hgen n (le_refl _) (Array.mkEmpty n) (by simp) (fun _ _ => by omega)
  simp only [Nat.sub_self, powExt5] at h0
  exact h0

/-- Exact fold of `20` columns combined with powers of `batchGamma` (lane `u < 8`). -/
def colCombAcc (cols : Array (Array Goldilocks)) (batchGamma : GoldilocksExt5) (u : Nat) :
    Nat → GoldilocksExt5
  | 0 => GoldilocksExt5.zero
  | c + 1 => (colCombAcc cols batchGamma u c).add
      ((powExt5 batchGamma c).mul (GoldilocksExt5.embed ((cols[c]!)[u]!)))

/-- Exact correspondence between `combineBaseColsLeaf cols batchGamma 8` and `colCombAcc`. -/
theorem combineBaseColsLeaf_eq {cols : Array (Array Goldilocks)} {batchGamma : GoldilocksExt5}
    (hsz : cols.size = 20) (hcol : ∀ c (hc : c < 20), (cols[c]'(by omega)).size = 8) :
    combineBaseColsLeaf cols batchGamma 8 =
      some (Array.ofFn (n := 8) fun u => colCombAcc cols batchGamma u.val 20) := by
  unfold combineBaseColsLeaf
  have hne : cols.isEmpty = false := by unfold Array.isEmpty; rw [hsz]; rfl
  have hall : cols.all (fun col => col.size == 8) = true := by
    rw [Array.all_eq_true]; intro c hc
    rw [beq_iff_eq]; exact hcol c (by omega)
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hall]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsz]
  congr 1
  have hgp := powersExt5_spec batchGamma 20
  generalize hgpEq : powersExt5 batchGamma 20 = gp at hgp ⊢
  clear hgpEq
  have hinner : ∀ (u : Nat) (rem : Nat) (hrem : rem ≤ 20),
      Id.run (forIn (m := Id) [0:rem] (colCombAcc cols batchGamma u (20 - rem))
        (fun c st => pure (.yield (st.add (gp[c + (20 - rem)]!.mul
          (GoldilocksExt5.embed ((cols[c + (20 - rem)]!)[u]!))))))) =
        colCombAcc cols batchGamma u 20 := by
    intro u rem; induction rem with
    | zero => intro _; rw [forIn_id_stdRange_eq_range', List.range'_zero, List.forIn_nil]; simp
    | succ r ih =>
      intro hrle
      set c0 : Nat := 20 - (r + 1)
      rw [forIn_id_stdRange_eq_range', List.range'_succ, List.forIn_cons]
      simp only [pure_bind, Nat.zero_add]
      have hgpC : gp[c0]! = powExt5 batchGamma c0 := by
        rw [getElem!_pos _ c0 (by rw [hgp.1]; omega)]; exact hgp.2 c0 (by omega) (by rw [hgp.1]; omega)
      rw [hgpC]
      have haccNext : (colCombAcc cols batchGamma u c0).add
          ((powExt5 batchGamma c0).mul (GoldilocksExt5.embed ((cols[c0]!)[u]!))) =
          colCombAcc cols batchGamma u (20 - r) := by
        rw [show 20 - r = c0 + 1 by omega]; rfl
      rw [haccNext]
      have hshift : forIn (m := Id) (List.range' 1 r 1) (colCombAcc cols batchGamma u (20 - r))
          (fun c st => pure (.yield (st.add (gp[c + c0]!.mul
            (GoldilocksExt5.embed ((cols[c + c0]!)[u]!)))))) =
          forIn (m := Id) (List.range' 0 r 1) (colCombAcc cols batchGamma u (20 - r))
          (fun c st => pure (.yield (st.add (gp[c + (20 - r)]!.mul
            (GoldilocksExt5.embed ((cols[c + (20 - r)]!)[u]!)))))) :=
        forIn_id_range'_shift_idx
          (fun c (st : GoldilocksExt5) => st.add (gp[c + c0]!.mul (GoldilocksExt5.embed ((cols[c + c0]!)[u]!))))
          (fun c (st : GoldilocksExt5) => st.add (gp[c + (20 - r)]!.mul (GoldilocksExt5.embed ((cols[c + (20 - r)]!)[u]!))))
          r 0 _ (fun j => by rw [show 0 + 1 + j + c0 = 0 + j + (20 - r) by omega])
      rw [hshift, ← forIn_id_stdRange_eq_range']; exact ih (by omega)
  have houter : ∀ (rem : Nat) (hrem : rem ≤ 8) (outAcc : Array GoldilocksExt5)
      (haSz : outAcc.size = 8 - rem),
      (∀ u (hu : u < 8 - rem), outAcc[u]'(by omega) = colCombAcc cols batchGamma u 20) →
      Id.run (forIn (m := Id) (List.range' (8 - rem) rem 1) outAcc (fun u st =>
        let acc := Id.run (forIn (m := Id) [0:20] GoldilocksExt5.zero
          (fun c a => pure (.yield (a.add (gp[c]!.mul (GoldilocksExt5.embed ((cols[c]!)[u]!)))))))
        pure (.yield (st.push acc)))) =
        Array.ofFn (n := 8) fun u => colCombAcc cols batchGamma u.val 20 := by
    intro rem; induction rem with
    | zero =>
      intro _ outAcc haSz haEq
      rw [List.range'_zero, List.forIn_nil]
      simp only [Id.run_pure]
      apply Array.ext
      · simp [haSz]
      · intro u hu _; rw [Array.getElem_ofFn]; exact haEq u (by omega)
    | succ r ih =>
      intro hrle outAcc haSz haEq
      set u0 : Nat := 8 - (r + 1)
      rw [List.range'_succ, List.forIn_cons]; simp only [pure_bind]
      have hin := hinner u0 20 (le_refl _)
      simp only [Nat.sub_self, Nat.add_zero, colCombAcc] at hin
      rw [hin, show u0 + 1 = 8 - r by omega]
      exact ih (by omega) (outAcc.push (colCombAcc cols batchGamma u0 20))
        (by rw [Array.size_push, haSz]; omega) (fun u hu => by
          by_cases heq : u = u0
          · subst heq; simp [Array.getElem_push, haSz]
          · rw [Array.getElem_push_lt (by omega)]; exact haEq u (by omega))
  rw [forIn_id_stdRange_eq_range']
  have h0 := houter 8 (le_refl _) (Array.mkEmpty 8) (by simp) (fun _ hu => by omega)
  simp only [Nat.sub_self] at h0
  exact h0

/-- Canonical `40`-word (`320 B`) round `r > 0` leaf word stream for `8` `GoldilocksExt5` elements. -/
def rposWordsOfVals (vals : Array GoldilocksExt5) : List UInt64 :=
  (List.range 8).flatMap fun u =>
    let x := vals[u]!
    [x.c0.val, x.c1.val, x.c2.val, x.c3.val, x.c4.val]

/-- Canonical `320 B` round `r > 0` leaf payload for `8` `GoldilocksExt5` elements. -/
def rposPayloadOfVals (vals : Array GoldilocksExt5) : ByteArray :=
  pushWords64 (rposWordsOfVals vals)

theorem rposWordsOfVals_length (vals : Array GoldilocksExt5) :
    (rposWordsOfVals vals).length = 40 := by
  unfold rposWordsOfVals
  rw [List.length_flatMap]
  have hm : ((List.range 8).map fun u => ([vals[u]!.c0.val, vals[u]!.c1.val, vals[u]!.c2.val, vals[u]!.c3.val, vals[u]!.c4.val]).length) =
      List.replicate 8 5 := by
    apply List.ext_getElem <;> simp
  rw [hm, List.sum_replicate]; rfl

theorem rposPayloadOfVals_size (vals : Array GoldilocksExt5) :
    (rposPayloadOfVals vals).size = 320 := by
  unfold rposPayloadOfVals
  rw [pushWords64_size, rposWordsOfVals_length]

theorem rposWordsOfVals_getD (vals : Array GoldilocksExt5) {u k : Nat} (hu : u < 8) (hk : k < 5) :
    (rposWordsOfVals vals).getD (5 * u + k) 0 =
      match k with
      | 0 => vals[u]!.c0.val
      | 1 => vals[u]!.c1.val
      | 2 => vals[u]!.c2.val
      | 3 => vals[u]!.c3.val
      | _ => vals[u]!.c4.val := by
  have hgen : ∀ (n u0 k0 : Nat) (f : Nat → List UInt64),
      (∀ i, (f i).length = 5) → u0 < n → k0 < 5 →
      ((List.range n).flatMap f).getD (5 * u0 + k0) 0 = (f u0).getD k0 0 := by
    intro n; induction n with
    | zero => intro _ _ _ _ h; omega
    | succ m ih =>
      intro u0 k0 f hflen hu0 hk0
      rw [List.range_succ (n := m), List.flatMap_append, List.flatMap_singleton]
      have hlenPre : ((List.range m).flatMap f).length = 5 * m := by
        rw [List.length_flatMap]
        have hm : ((List.range m).map fun i => (f i).length) = List.replicate m 5 := by
          apply List.ext_getElem <;> simp [hflen]
        rw [hm, List.sum_replicate]; simp [Nat.mul_comm]
      by_cases hlt : u0 < m
      · have hidx : 5 * u0 + k0 < ((List.range m).flatMap f).length := by omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left hidx, ← List.getD_eq_getElem _ 0 hidx]
        exact ih u0 k0 f hflen hlt hk0
      · have hueq : u0 = m := by omega
        subst hueq
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlenPre, hflen]; omega),
          List.getElem_append_right (by omega), ← List.getD_eq_getElem _ 0 (by rw [hflen]; omega)]
        simp [hlenPre, show 5 * u0 + k0 - 5 * u0 = k0 by omega]
  have h1 := hgen 8 u k (fun i => [vals[i]!.c0.val, vals[i]!.c1.val, vals[i]!.c2.val, vals[i]!.c3.val, vals[i]!.c4.val])
    (fun _ => rfl) hu hk
  unfold rposWordsOfVals
  have hkeq : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hkeq with rfl | rfl | rfl | rfl | rfl <;> simpa using h1

theorem rposWordsOfVals_getD_ge (vals : Array GoldilocksExt5) {i : Nat} (hi : 40 ≤ i) :
    (rposWordsOfVals vals).getD i 0 = 0 := by
  rw [List.getD_eq_default _ _ (by rw [rposWordsOfVals_length]; omega)]

private theorem ext5_ofBytesAt?_eq_of_words {bs : ByteArray} {off : Nat} {x : GoldilocksExt5}
    (h40 : off + 40 ≤ bs.size)
    (h0 : LittleEndian.word64 bs off = x.c0.val)
    (h1 : LittleEndian.word64 bs (off + 8) = x.c1.val)
    (h2 : LittleEndian.word64 bs (off + 16) = x.c2.val)
    (h3 : LittleEndian.word64 bs (off + 24) = x.c3.val)
    (h4 : LittleEndian.word64 bs (off + 32) = x.c4.val) :
    GoldilocksExt5.ofBytesAt? bs off = some x := by
  unfold GoldilocksExt5.ofBytesAt?
  simp only [h40, ↓reduceIte]
  have hw : ∀ k (hk : k + 8 ≤ bs.size),
      (let b (j : Nat) : UInt64 := (bs.get! (k + j)).toUInt64
       b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
       (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)) =
      LittleEndian.word64 bs k := fun k hk => getU64LE_eq_word64 hk
  rw [hw off (by omega), hw (off + 8) (by omega), hw (off + 16) (by omega),
      hw (off + 24) (by omega), hw (off + 32) (by omega), h0, h1, h2, h3, h4]
  unfold GoldilocksExt5.ofCanonical? Goldilocks.ofCanonical?
  simp [x.c0.canonical, x.c1.canonical, x.c2.canonical, x.c3.canonical, x.c4.canonical]

/-- Symbolic helper for `decodeExt5Leaf`: keeps `n` abstract so the kernel never unrolls `forIn [0:n]`. -/
private theorem decodeExt5Leaf_eq (n : Nat) (bs : ByteArray) (vals : Array GoldilocksExt5)
    (hbsSz : bs.size = n * 40) (hsz : vals.size = n)
    (hbsW : ∀ u, u < n → ∀ k, k < 5 →
      LittleEndian.word64 bs (40 * u + 8 * k) =
        match k with | 0 => vals[u]!.c0.val | 1 => vals[u]!.c1.val | 2 => vals[u]!.c2.val
                     | 3 => vals[u]!.c3.val | _ => vals[u]!.c4.val) :
    decodeExt5Leaf bs n = some vals := by
  unfold decodeExt5Leaf
  rw [hbsSz]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  let decStep : Nat → Array GoldilocksExt5 × Nat → Option (ForInStep (Array GoldilocksExt5 × Nat)) :=
    fun _ st =>
      match GoldilocksExt5.ofBytesAt? bs st.2 with
      | some x => pure (ForInStep.yield (st.1.push x, st.2 + 40))
      | none => do failure; pure (ForInStep.yield (st.1, st.2))
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ n) (acc : Array GoldilocksExt5)
      (haSz : acc.size = n - rem),
      (∀ u (hu : u < n - rem), acc[u]'(by omega) = vals[u]'(by omega)) →
      forIn (m := Option) [0:rem] (acc, 40 * (n - rem)) decStep =
        some (vals, 40 * n) := by
    intro rem; induction rem with
    | zero =>
      intro _ acc haSz haEq
      rw [forIn_stdRange_eq_range', List.range'_zero, List.forIn_nil]
      congr 1; apply Prod.ext
      · dsimp only; apply Array.ext
        · rw [haSz, Nat.sub_zero, hsz]
        · intro u hu _; exact haEq u (by omega)
      · dsimp only; rw [Nat.sub_zero]
    | succ r ih =>
      intro hrle acc haSz haEq
      set u0 : Nat := n - (r + 1)
      have hu0Lt : u0 < n := by omega
      set x0 : GoldilocksExt5 := vals[u0]'(by omega)
      have hx0Bang : vals[u0]! = x0 := getElem!_pos vals u0 (by omega)
      have hofB : GoldilocksExt5.ofBytesAt? bs (40 * u0) = some x0 :=
        ext5_ofBytesAt?_eq_of_words (by omega)
          (by simpa [hx0Bang] using hbsW u0 hu0Lt 0 (by decide))
          (by simpa [hx0Bang] using hbsW u0 hu0Lt 1 (by decide))
          (by simpa [hx0Bang] using hbsW u0 hu0Lt 2 (by decide))
          (by simpa [hx0Bang] using hbsW u0 hu0Lt 3 (by decide))
          (by have h := hbsW u0 hu0Lt 4 (by decide); rw [hx0Bang] at h; exact h)
      rw [forIn_stdRange_eq_range', List.range'_succ, List.forIn_cons]
      dsimp only [decStep]; rw [hofB, option_pure_bind]; dsimp only
      rw [forIn_range'_shift (fun st => decStep 0 st) r 1, ← forIn_stdRange_eq_range']
      rw [show 40 * u0 + 40 = 40 * (n - r) by omega]
      exact ih (by omega) (acc.push x0) (by rw [Array.size_push, haSz]; omega) (fun u hu => by
        by_cases heq : u = u0
        · subst heq; simp [Array.getElem_push, haSz, x0]
        · rw [Array.getElem_push_lt (by omega)]; exact haEq u (by omega))
  have h0 := hloop n (le_refl _) (Array.mkEmpty n) (by simp) (fun _ hu => by omega)
  simp only [Nat.sub_self, Nat.mul_zero] at h0
  change (forIn (m := Option) [0:n] (Array.mkEmpty n, 0) decStep >>= fun s => some s.1) = some vals
  rw [h0, option_bind_some]

/-- `decodeExt5Leaf (rposPayloadOfVals vals) 8 = some vals` for any `8`-element `GoldilocksExt5` array! -/
theorem decodeExt5Leaf_rposPayload {vals : Array GoldilocksExt5} (hsz : vals.size = 8) :
    decodeExt5Leaf (rposPayloadOfVals vals) 8 = some vals :=
  decodeExt5Leaf_eq 8 (rposPayloadOfVals vals) vals (rposPayloadOfVals_size vals) hsz
    (fun u hu k hk => by
      unfold rposPayloadOfVals
      rw [show 40 * u + 8 * k = 8 * (5 * u + k) by omega, word64_pushWords64_at,
        rposWordsOfVals_getD vals hu hk]
      rcases k with _ | _ | _ | _ | _ <;> rfl)

end LeafPayloads

section LeafHashFsm

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- Helper: execute `4` alternating `opMrkLeafR0Even`/`opMrkLeafR0Odd` pairs (`8` lanes)
starting at `a0 = aStart`, `e.c0 = pairBase`, `y = yVal`, adding `yVal * embed(v_u)` into
`mem[base + aStart + u]` (`u = 0..7`) and recording `(v_{2k}, v_{2k+1})` in `tape.packTable (pairBase + k)`! -/
theorem elim_leaf8Lanes {base bStart aStart pairBase fuel : Nat} {yVal : GoldilocksExt5} {s : FsmState}
    (hslice : PhaseSlice table bStart (seqEmit bStart
      [ iOp opMrkLeafR0Even base 1 0, iOp opMrkLeafR0Odd base 1 0,
        iOp opMrkLeafR0Even base 1 0, iOp opMrkLeafR0Odd base 1 0,
        iOp opMrkLeafR0Even base 1 0, iOp opMrkLeafR0Odd base 1 0,
        iOp opMrkLeafR0Even base 1 0, iOp opMrkLeafR0Odd base 1 0 ]))
    (hst : s.st = bStart)
    (ha0 : s.a0 = Goldilocks.ofNat aStart)
    (he0 : s.e.c0 = Goldilocks.ofNat pairBase)
    (hy : s.y = yVal)
    (hbaseLt : base + aStart + 8 < Goldilocks.order)
    (hpLt : pairBase + 4 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (vs : Array Goldilocks) (f' : Nat) (s' : FsmState),
      vs.size = 8 ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = bStart + 8 ∧
      s'.a0 = Goldilocks.ofNat (aStart + 8) ∧
      s'.e.c0 = Goldilocks.ofNat (pairBase + 4) ∧
      s'.y = yVal ∧
      (∀ k (_ : k < 4) (h1 : 2 * k < vs.size) (h2 : 2 * k + 1 < vs.size),
        tape.packTable (pairBase + k) = ((vs[2 * k]'h1).val, (vs[2 * k + 1]'h2).val)) ∧
      (∀ u (_ : u < 8) (hu' : u < vs.size),
        s'.mem (base + aStart + u) =
          (yVal.mul (GoldilocksExt5.embed (vs[u]'hu'))).add (s.mem (base + aStart + u))) ∧
      MemKept s.mem s'.mem (fun a => ¬(base + aStart ≤ a ∧ a < base + aStart + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have h1 : ∀ (k : Nat) (hk : k < 4) {f0 : Nat} {s0 : FsmState},
      s0.st = bStart + 2 * k →
      s0.a0 = Goldilocks.ofNat (aStart + 2 * k) →
      s0.e.c0 = Goldilocks.ofNat (pairBase + k) →
      s0.y = yVal →
      runWhirVerFsmFuel table pubIo memSize tape f0 s0 = some true →
      ∃ (v0 v1 : Goldilocks) (f2 : Nat) (s2 : FsmState),
        f2 < f0 ∧ s0.step < s2.step ∧ s2.st = bStart + 2 * (k + 1) ∧
        s2.a0 = Goldilocks.ofNat (aStart + 2 * (k + 1)) ∧
        s2.e.c0 = Goldilocks.ofNat (pairBase + (k + 1)) ∧
        s2.y = yVal ∧
        tape.packTable (pairBase + k) = (v0.val, v1.val) ∧
        s2.mem (base + aStart + 2 * k) = (yVal.mul (GoldilocksExt5.embed v0)).add (s0.mem (base + aStart + 2 * k)) ∧
        s2.mem (base + aStart + (2 * k + 1)) = (yVal.mul (GoldilocksExt5.embed v1)).add (s0.mem (base + aStart + (2 * k + 1))) ∧
        MemKept s0.mem s2.mem (fun a => a ≠ base + aStart + 2 * k ∧ a ≠ base + aStart + (2 * k + 1)) ∧
        runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := by
    intro k hk f0 s0 hst0 ha0_0 he0_0 hy0 hr0
    have haN0 : s0.a0.toNat = aStart + 2 * k := by rw [ha0_0]; exact gl_toNat_ofNat_lt (by omega)
    have htblE : table[s0.st]? = some (PhaseEntry.ofNat opMrkLeafR0Even base 1 0 (bStart + (2 * k + 1))) := by
      rw [hst0]
      have hkeq : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hkeq with rfl | rfl | rfl | rfl
      · ps_at hslice, 0
      · ps_at hslice, 2
      · ps_at hslice, 4
      · ps_at hslice, 6
    have htblO : table[bStart + (2 * k + 1)]? = some (PhaseEntry.ofNat opMrkLeafR0Odd base 1 0 (bStart + 2 * (k + 1))) := by
      have hkeq : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hkeq with rfl | rfl | rfl | rfl
      · ps_at hslice, 1
      · ps_at hslice, 3
      · ps_at hslice, 5
      · ps_at hslice, 7
    obtain ⟨_, f1, hf1, hr1⟩ := elim_leafR0Even htblE (by rw [haN0]; omega) hr0
    set v0 : Goldilocks := tape.witScalar s0.step
    have ha1_eq : s0.a0.add Goldilocks.one = Goldilocks.ofNat (aStart + (2 * k + 1)) := by
      rw [ha0_0, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]; rw [Nat.add_assoc]
    have haN1 : (s0.a0.add Goldilocks.one).toNat = aStart + (2 * k + 1) := by
      rw [ha1_eq]; exact gl_toNat_ofNat_lt (by omega)
    obtain ⟨_, hpk, f2, hf2, hr2⟩ := elim_leafR0Odd htblO (by dsimp only; rw [haN1]; omega) hr1
    set v1 : Goldilocks := tape.witScalar (s0.step + 1)
    dsimp only at hpk hr2
    rw [he0_0, gl_toNat_ofNat_lt (by omega), gl_toNat_toUInt64, gl_toNat_toUInt64] at hpk
    obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
    refine ⟨v0, v1, f2, s2, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2],
      by rw [hs2]; dsimp only; rw [ha1_eq, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
          show aStart + (2 * k + 1) + 1 = aStart + 2 * (k + 1) by omega],
      by rw [hs2]; dsimp only; rw [he0_0, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, Nat.add_assoc],
      by rw [hs2]; exact hy0, hpk,
      by rw [hs2]; dsimp only; rw [haN1, haN0, show base + (aStart + (2 * k + 1)) = base + aStart + (2 * k + 1) by omega,
          show base + (aStart + 2 * k) = base + aStart + 2 * k by omega, mw_ne (by omega), mw_eq, hy0],
      by rw [hs2]; dsimp only; rw [haN1, haN0, show base + (aStart + (2 * k + 1)) = base + aStart + (2 * k + 1) by omega,
          show base + (aStart + 2 * k) = base + aStart + 2 * k by omega, mw_eq, mw_ne (by omega), hy0],
      fun a ha => by rw [hs2]; dsimp only; rw [haN1, haN0, mw_ne (by omega), mw_ne (by omega)], hr2⟩
  obtain ⟨v0, v1, f1, s1, hf1, hst1s, hst1, ha1, he1, hy1, hpk0, hm0, hm1, hk1, hr1⟩ := h1 0 (by decide) hst ha0 he0 hy hrun
  obtain ⟨v2, v3, f2, s2, hf2, hst2s, hst2, ha2, he2, hy2, hpk1, hm2, hm3, hk2, hr2⟩ := h1 1 (by decide) hst1 ha1 he1 hy1 hr1
  obtain ⟨v4, v5, f3, s3, hf3, hst3s, hst3, ha3, he3, hy3, hpk2, hm4, hm5, hk3, hr3⟩ := h1 2 (by decide) hst2 ha2 he2 hy2 hr2
  obtain ⟨v6, v7, f4, s4, hf4, hst4s, hst4, ha4, he4, hy4, hpk3, hm6, hm7, hk4, hr4⟩ := h1 3 (by decide) hst3 ha3 he3 hy3 hr3
  refine ⟨#[v0, v1, v2, v3, v4, v5, v6, v7], f4, s4, rfl, by omega, by omega, hst4, ha4, he4, hy4, ?_, ?_, ?_, hr4⟩
  · intro k hk _ _
    have hkeq : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hkeq with rfl | rfl | rfl | rfl
    · exact hpk0
    · exact hpk1
    · exact hpk2
    · exact hpk3
  · intro u hu _
    have hueq : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
    rcases hueq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hk4 _ ⟨by omega, by omega⟩, hk3 _ ⟨by omega, by omega⟩, hk2 _ ⟨by omega, by omega⟩]; exact hm0
    · rw [hk4 _ ⟨by omega, by omega⟩, hk3 _ ⟨by omega, by omega⟩, hk2 _ ⟨by omega, by omega⟩]; exact hm1
    · rw [hk4 _ ⟨by omega, by omega⟩, hk3 _ ⟨by omega, by omega⟩, hm2, hk1 _ ⟨by omega, by omega⟩]; rfl
    · rw [hk4 _ ⟨by omega, by omega⟩, hk3 _ ⟨by omega, by omega⟩, hm3, hk1 _ ⟨by omega, by omega⟩]; rfl
    · rw [hk4 _ ⟨by omega, by omega⟩, hm4, hk2 _ ⟨by omega, by omega⟩, hk1 _ ⟨by omega, by omega⟩]; rfl
    · rw [hk4 _ ⟨by omega, by omega⟩, hm5, hk2 _ ⟨by omega, by omega⟩, hk1 _ ⟨by omega, by omega⟩]; rfl
    · rw [hm6, hk3 _ ⟨by omega, by omega⟩, hk2 _ ⟨by omega, by omega⟩, hk1 _ ⟨by omega, by omega⟩]; rfl
    · rw [hm7, hk3 _ ⟨by omega, by omega⟩, hk2 _ ⟨by omega, by omega⟩, hk1 _ ⟨by omega, by omega⟩]; rfl
  · intro a ha
    rw [hk4 a ⟨by omega, by omega⟩, hk3 a ⟨by omega, by omega⟩, hk2 a ⟨by omega, by omega⟩, hk1 a ⟨by omega, by omega⟩]

/-- Helper: execute `iB2Call b2HCur none tloAddr none t6 f0 isFirst goto?` (`5` instructions). -/
theorem elim_iB2Call_mem {bStart tloAddr f0 isFirst tgt fuel : Nat}
    {hCur tlo prev : Nat} {s : FsmState}
    (hslice : PhaseSlice table bStart (seqEmit bStart
      (iB2Call H4MemLayout.b2HCur none tloAddr none H4MemLayout.t6 f0 isFirst (some tgt))))
    (hst : s.st = bStart) (hf0 : f0 < 2) (his : isFirst < 2)
    (htloAddr : tloAddr < Goldilocks.order)
    (htlo : (s.mem tloAddr).c0 = Goldilocks.ofNat tlo) (htloLt : tlo < Goldilocks.order)
    (hprev : (s.mem H4MemLayout.t6).c0 = Goldilocks.ofNat prev) (hprevLt : prev < Goldilocks.order)
    (hh : (s.mem H4MemLayout.b2HCur).c0 = Goldilocks.ofNat hCur) (hhLt : hCur < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    tlo < 2 ^ 32 ∧ (isFirst = 1 → prev < numBlake2bDomains) ∧
    tape.b2Table hCur =
      Blake2b.compress (if isFirst == 1 then blake2bDomainH0 prev else tape.b2Table prev)
        (packTableBlock tape.packTable hCur) tlo.toUInt64 0 (f0 == 1) ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = tgt ∧ s'.mem = s.mem ∧ s'.y = s.y ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  unfold iB2Call at hslice; dsimp only at hslice
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hslice, 0) htloAddr hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_movA1 (by ps_at hslice, 1) hr1; dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadE_abs (by ps_at hslice, 2) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_loadA0_abs (by ps_at hslice, 3) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
  obtain ⟨htlo32, hdom, hb2, f5, hf5, hr5⟩ := elim_b2Call (by ps_at hslice, 4) hf0 his hr4
  dsimp only at htlo32 hdom hb2 hr5
  rw [htlo, gl_toNat_ofNat_lt htloLt] at htlo32 hb2
  rw [hprev, gl_toNat_ofNat_lt hprevLt] at hdom hb2
  rw [hh, gl_toNat_ofNat_lt hhLt] at hb2
  obtain ⟨s5, hs5, hr5⟩ : ∃ s5, s5 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f5 s5 = some true := ⟨_, rfl, hr5⟩
  exact ⟨htlo32, hdom, hb2, f5, s5, by omega, by rw [hs5]; dsimp only; omega, by rw [hs5],
    by rw [hs5], by rw [hs5], hr5⟩

/-- Helper: execute `iB2Call b2HCur none tloAddr none t6 f0 isFirst none` (`5` instructions, fallthrough). -/
theorem elim_iB2Call_mem_fall {bStart tloAddr f0 isFirst fuel : Nat}
    {hCur tlo prev : Nat} {s : FsmState}
    (hslice : PhaseSlice table bStart (seqEmit bStart
      (iB2Call H4MemLayout.b2HCur none tloAddr none H4MemLayout.t6 f0 isFirst none)))
    (hst : s.st = bStart) (hf0 : f0 < 2) (his : isFirst < 2)
    (htloAddr : tloAddr < Goldilocks.order)
    (htlo : (s.mem tloAddr).c0 = Goldilocks.ofNat tlo) (htloLt : tlo < Goldilocks.order)
    (hprev : (s.mem H4MemLayout.t6).c0 = Goldilocks.ofNat prev) (hprevLt : prev < Goldilocks.order)
    (hh : (s.mem H4MemLayout.b2HCur).c0 = Goldilocks.ofNat hCur) (hhLt : hCur < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    tlo < 2 ^ 32 ∧ (isFirst = 1 → prev < numBlake2bDomains) ∧
    tape.b2Table hCur =
      Blake2b.compress (if isFirst == 1 then blake2bDomainH0 prev else tape.b2Table prev)
        (packTableBlock tape.packTable hCur) tlo.toUInt64 0 (f0 == 1) ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = bStart + 5 ∧ s'.mem = s.mem ∧ s'.y = s.y ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  unfold iB2Call at hslice; dsimp only at hslice
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hslice, 0) htloAddr hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_movA1 (by ps_at hslice, 1) hr1; dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadE_abs (by ps_at hslice, 2) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_loadA0_abs (by ps_at hslice, 3) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
  obtain ⟨htlo32, hdom, hb2, f5, hf5, hr5⟩ := elim_b2Call (by ps_at hslice, 4) hf0 his hr4
  dsimp only at htlo32 hdom hb2 hr5
  rw [htlo, gl_toNat_ofNat_lt htloLt] at htlo32 hb2
  rw [hprev, gl_toNat_ofNat_lt hprevLt] at hdom hb2
  rw [hh, gl_toNat_ofNat_lt hhLt] at hb2
  obtain ⟨s5, hs5, hr5⟩ : ∃ s5, s5 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f5 s5 = some true := ⟨_, rfl, hr5⟩
  exact ⟨htlo32, hdom, hb2, f5, s5, by omega, by rw [hs5]; dsimp only; omega, by rw [hs5],
    by rw [hs5], by rw [hs5], hr5⟩

/-! ## 2. Phase 3d Round-0 Leaf Hashing (`pcs.phase3d + 27 → pcs.phase3f`) -/

/-- Decomposed instruction slices for `emitPhase3d` (`85` instructions at `pcs.phase3d`). -/
structure Phase3dSlices (table : Array PhaseEntry) (sp : ScheduleParams) (pcs : SubPc) : Prop where
  hNuPre  : PhaseSlice table pcs.phase3d (seqEmit pcs.phase3d
    [ iOp opChWitA0 0 0 0, iBrEq 0 pcs.failPc, iStoreA0 H4MemLayout.nUnique,
      iOp opChSplitU64 splitModeByte 0 0 ])
  hNuC1   : PhaseSlice table (pcs.phase3d + 4) (seqEmit (pcs.phase3d + 4) (iCopyReg regA1))
  hULoop  : PhaseSlice table (pcs.phase3d + 6) (seqEmit (pcs.phase3d + 6)
    [ iBrEqElse 0 (pcs.phase3d + 7) pcs.failPc,
      iStoreImm H4MemLayout.i0 0,
      iLoadE H4MemLayout.nUnique, iSubMem H4MemLayout.i0, iOp opChGetE0 0 0 0,
      iBrEq 0 (pcs.phase3f + 71),
      iOp opChWitA0 0 0 0, iStoreA0 H4MemLayout.t0, iOp opChSetE0 0 0 0,
      iMulMem H4MemLayout.constExtX, iAddMem H4MemLayout.rCur, iAddMem H4MemLayout.constOne ])
  hStTag  : PhaseSlice table (pcs.phase3d + 18) (seqEmit (pcs.phase3d + 18)
    (iStoreIdxE sp.L.leafTag H4MemLayout.i0))
  hCosZ   : PhaseSlice table (pcs.phase3d + 20) (seqEmit (pcs.phase3d + 20)
    [ iLoadE H4MemLayout.constZero, iSetA0 0,
      iOp opMStoreE H4MemLayout.cosetBuf 1 0, iAddA0 1, iBrEqElse 8 (pcs.phase3d + 25) (pcs.phase3d + 22),
      iLoadA0 H4MemLayout.rCur, iBrEqElse 0 (pcs.phase3d + 27) pcs.phase3e,
      iLoadY H4MemLayout.constOne, iStoreImm H4MemLayout.t6 3, iStoreImm H4MemLayout.i1 0,
      iStoreImm H4MemLayout.t7 0,
      iLoadA0 H4MemLayout.i1, iBrEq 10 pcs.phase3f,
      iLoadA0 H4MemLayout.t7, iOp opChStoreA0 H4MemLayout.t7 0 128,
      iLoadA0 H4MemLayout.b2NextH, iStoreA0 H4MemLayout.b2HCur, iOp opChStoreA0 H4MemLayout.b2NextH 0 26,
      iLoadA0 H4MemLayout.b2HCur, iOp opMRegLin regA0 7 0, iStoreA0 H4MemLayout.b2PairId,
      iStoreImm H4MemLayout.i2 0,
      iLoadA0 H4MemLayout.i2, iBrEq 2 (pcs.phase3d + 63),
      iLoadE H4MemLayout.b2PairId, iSetA0 0 ])
  hR0Lanes : PhaseSlice table (pcs.phase3d + 46) (seqEmit (pcs.phase3d + 46)
    [ iOp opMrkLeafR0Even H4MemLayout.cosetBuf 1 0, iOp opMrkLeafR0Odd H4MemLayout.cosetBuf 1 0,
      iOp opMrkLeafR0Even H4MemLayout.cosetBuf 1 0, iOp opMrkLeafR0Odd H4MemLayout.cosetBuf 1 0,
      iOp opMrkLeafR0Even H4MemLayout.cosetBuf 1 0, iOp opMrkLeafR0Odd H4MemLayout.cosetBuf 1 0,
      iOp opMrkLeafR0Even H4MemLayout.cosetBuf 1 0, iOp opMrkLeafR0Odd H4MemLayout.cosetBuf 1 0 ])
  hR0ColT : PhaseSlice table (pcs.phase3d + 54) (seqEmit (pcs.phase3d + 54)
    [ iStoreE H4MemLayout.b2PairId, iLoadE H4MemLayout.batchGamma, iSetA0 0,
      iOp opChMovJ 0 0 0, iOp opMHorner H4MemLayout.constZero 0 0,
      iStoreE H4MemLayout.t5, iLoadY H4MemLayout.t5 ])
  hR0IncC : PhaseSlice table (pcs.phase3d + 61) (seqEmit (pcs.phase3d + 61)
    (iIncMemTo H4MemLayout.i2 (pcs.phase3d + 42)))
  hR0Br   : PhaseSlice table (pcs.phase3d + 63) (seqEmit (pcs.phase3d + 63)
    [ iLoadA0 H4MemLayout.i1, iBrEq 0 (pcs.phase3d + 71), iBrEq 9 (pcs.phase3d + 76) ])
  hR0B2M  : PhaseSlice table (pcs.phase3d + 66) (seqEmit (pcs.phase3d + 66)
    (iB2Call H4MemLayout.b2HCur none H4MemLayout.t7 none H4MemLayout.t6 0 0 (some (pcs.phase3d + 81))))
  hR0B2F  : PhaseSlice table (pcs.phase3d + 71) (seqEmit (pcs.phase3d + 71)
    (iB2Call H4MemLayout.b2HCur none H4MemLayout.t7 none H4MemLayout.t6 0 1 (some (pcs.phase3d + 81))))
  hR0B2L  : PhaseSlice table (pcs.phase3d + 76) (seqEmit (pcs.phase3d + 76)
    (iB2Call H4MemLayout.b2HCur none H4MemLayout.t7 none H4MemLayout.t6 1 0 none))
  hR0Nxt  : PhaseSlice table (pcs.phase3d + 81) (seqEmit (pcs.phase3d + 81)
    ([ iLoadE H4MemLayout.b2HCur, iStoreE H4MemLayout.t6 ] ++
     iIncMemTo H4MemLayout.i1 (pcs.phase3d + 31)))

theorem peel_phase3d {sp : ScheduleParams} {pcs : SubPc}
    (h3d : PhaseSlice table pcs.phase3d (emitPhase3d sp pcs)) :
    Phase3dSlices table sp pcs := by
  unfold emitPhase3d at h3d
  simp only [List.append_assoc] at h3d
  obtain ⟨hNuPre, h1⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opChWitA0 0 0 0, iBrEq 0 pcs.failPc, iStoreA0 H4MemLayout.nUnique,
      iOp opChSplitU64 splitModeByte 0 0 ]) h3d
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h1
  obtain ⟨hNuC1, h2⟩ := phaseSlice_seqEmit_split h1
  simp only [iCopyReg, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h2
  obtain ⟨hULoop, h3⟩ := phaseSlice_seqEmit_split (xs :=
    [ iBrEqElse 0 (pcs.phase3d + 7) pcs.failPc,
      iStoreImm H4MemLayout.i0 0,
      iLoadE H4MemLayout.nUnique, iSubMem H4MemLayout.i0, iOp opChGetE0 0 0 0,
      iBrEq 0 (pcs.phase3f + 71),
      iOp opChWitA0 0 0 0, iStoreA0 H4MemLayout.t0, iOp opChSetE0 0 0 0,
      iMulMem H4MemLayout.constExtX, iAddMem H4MemLayout.rCur, iAddMem H4MemLayout.constOne ]) h2
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h3
  obtain ⟨hStTag, h4⟩ := phaseSlice_seqEmit_split h3
  simp only [iStoreIdxE, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h4
  obtain ⟨hCosZ, h5⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadE H4MemLayout.constZero, iSetA0 0,
      iOp opMStoreE H4MemLayout.cosetBuf 1 0, iAddA0 1, iBrEqElse 8 (pcs.phase3d + 25) (pcs.phase3d + 22),
      iLoadA0 H4MemLayout.rCur, iBrEqElse 0 (pcs.phase3d + 27) pcs.phase3e,
      iLoadY H4MemLayout.constOne, iStoreImm H4MemLayout.t6 3, iStoreImm H4MemLayout.i1 0,
      iStoreImm H4MemLayout.t7 0,
      iLoadA0 H4MemLayout.i1, iBrEq 10 pcs.phase3f,
      iLoadA0 H4MemLayout.t7, iOp opChStoreA0 H4MemLayout.t7 0 128,
      iLoadA0 H4MemLayout.b2NextH, iStoreA0 H4MemLayout.b2HCur, iOp opChStoreA0 H4MemLayout.b2NextH 0 26,
      iLoadA0 H4MemLayout.b2HCur, iOp opMRegLin regA0 7 0, iStoreA0 H4MemLayout.b2PairId,
      iStoreImm H4MemLayout.i2 0,
      iLoadA0 H4MemLayout.i2, iBrEq 2 (pcs.phase3d + 63),
      iLoadE H4MemLayout.b2PairId, iSetA0 0 ]) h4
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h5
  obtain ⟨hR0Lanes, h6⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opMrkLeafR0Even H4MemLayout.cosetBuf 1 0, iOp opMrkLeafR0Odd H4MemLayout.cosetBuf 1 0,
      iOp opMrkLeafR0Even H4MemLayout.cosetBuf 1 0, iOp opMrkLeafR0Odd H4MemLayout.cosetBuf 1 0,
      iOp opMrkLeafR0Even H4MemLayout.cosetBuf 1 0, iOp opMrkLeafR0Odd H4MemLayout.cosetBuf 1 0,
      iOp opMrkLeafR0Even H4MemLayout.cosetBuf 1 0, iOp opMrkLeafR0Odd H4MemLayout.cosetBuf 1 0 ]) h5
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h6
  obtain ⟨hR0ColT, h7⟩ := phaseSlice_seqEmit_split (xs :=
    [ iStoreE H4MemLayout.b2PairId, iLoadE H4MemLayout.batchGamma, iSetA0 0,
      iOp opChMovJ 0 0 0, iOp opMHorner H4MemLayout.constZero 0 0,
      iStoreE H4MemLayout.t5, iLoadY H4MemLayout.t5 ]) h6
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h7
  obtain ⟨hR0IncC, h8⟩ := phaseSlice_seqEmit_split h7
  simp only [iIncMemTo_len, Nat.add_assoc, Nat.reduceAdd] at h8
  obtain ⟨hR0Br, h9⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.i1, iBrEq 0 (pcs.phase3d + 71), iBrEq 9 (pcs.phase3d + 76) ]) h8
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h9
  obtain ⟨hR0B2M, h10⟩ := phaseSlice_seqEmit_split h9
  simp only [iB2Call, List.length_append, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h10
  obtain ⟨hR0B2F, h11⟩ := phaseSlice_seqEmit_split h10
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h11
  obtain ⟨hR0B2L, hR0Nxt⟩ := phaseSlice_seqEmit_split h11
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at hR0Nxt
  exact ⟨hNuPre, hNuC1, hULoop, hStTag, hCosZ, hR0Lanes, hR0ColT, hR0IncC, hR0Br, hR0B2M, hR0B2F, hR0B2L, hR0Nxt⟩



/-- Decomposed instruction slices for `emitPhase3e` (`107` instructions at `pcs.phase3e`). -/
structure Phase3eSlices (table : Array PhaseEntry) (pcs : SubPc) : Prop where
  hInit  : PhaseSlice table pcs.phase3e (seqEmit pcs.phase3e
    [ iLoadE H4MemLayout.constZero, iSetA0 0,
      iOp opMStoreE H4MemLayout.leafVals 1 0, iAddA0 1, iBrEqElse 40 (pcs.phase3e + 5) (pcs.phase3e + 2),
      iLoadY H4MemLayout.constOne, iStoreImm H4MemLayout.t6 3, iStoreImm H4MemLayout.i1 0,
      iStoreImm H4MemLayout.t7 0,
      iLoadA0 H4MemLayout.i1, iBrEq 3 (pcs.phase3e + 82),
      iLoadA0 H4MemLayout.b2NextH, iStoreA0 H4MemLayout.b2HCur, iOp opChStoreA0 H4MemLayout.b2NextH 0 26,
      iLoadA0 H4MemLayout.b2HCur, iOp opMRegLin regA0 7 0, iStoreA0 H4MemLayout.b2PairId,
      iLoadA0 H4MemLayout.i1, iBrEq 2 (pcs.phase3e + 52),
      iLoadE H4MemLayout.b2PairId, iLoadA0 H4MemLayout.t7 ])
  hFullA : PhaseSlice table (pcs.phase3e + 21) (seqEmit (pcs.phase3e + 21)
    [ iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0 ])
  hFullB : PhaseSlice table (pcs.phase3e + 29) (seqEmit (pcs.phase3e + 29)
    [ iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0 ])
  hFullT : PhaseSlice table (pcs.phase3e + 37) (seqEmit (pcs.phase3e + 37)
    [ iStoreA0 H4MemLayout.t7, iOp opMRegLin regA0 7 0, iStoreA0 H4MemLayout.t5,
      iLoadA0 H4MemLayout.i1, iBrEq 0 (pcs.phase3e + 47) ])
  hB2Mid : PhaseSlice table (pcs.phase3e + 42) (seqEmit (pcs.phase3e + 42)
    (iB2Call H4MemLayout.b2HCur none H4MemLayout.t5 none H4MemLayout.t6 0 0 (some (pcs.phase3e + 78))))
  hB2Fst : PhaseSlice table (pcs.phase3e + 47) (seqEmit (pcs.phase3e + 47)
    (iB2Call H4MemLayout.b2HCur none H4MemLayout.t5 none H4MemLayout.t6 0 1 (some (pcs.phase3e + 78))))
  hLstP  : PhaseSlice table (pcs.phase3e + 52) (seqEmit (pcs.phase3e + 52)
    [ iLoadE H4MemLayout.b2PairId, iLoadA0 H4MemLayout.t7 ])
  hLst8  : PhaseSlice table (pcs.phase3e + 54) (seqEmit (pcs.phase3e + 54)
    [ iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0 ])
  hLstZ1 : PhaseSlice table (pcs.phase3e + 62) (seqEmit (pcs.phase3e + 62)
    [ iOp opChGetE0 0 0 0, iOp opChMovIdx 0 0 0, iSetA0 0,
      iOp opChMovA1 0 0 0, iOp opChSetE0 0 0 0 ])
  hLstC  : PhaseSlice table (pcs.phase3e + 67) (seqEmit (pcs.phase3e + 67) (iCopyReg regIdx))
  hLstZ2 : PhaseSlice table (pcs.phase3e + 69) (seqEmit (pcs.phase3e + 69)
    [ iOp opChPackValPair 0 0 0, iOp opChPackValPair 0 0 0,
      iOp opChPackValPair 0 0 0, iOp opChPackValPair 0 0 0 ])
  hB2Lst : PhaseSlice table (pcs.phase3e + 73) (seqEmit (pcs.phase3e + 73)
    (iB2Call H4MemLayout.b2HCur (some 320) 0 none H4MemLayout.t6 1 0 none))
  hBlkN  : PhaseSlice table (pcs.phase3e + 78) (seqEmit (pcs.phase3e + 78)
    ([ iLoadE H4MemLayout.b2HCur, iStoreE H4MemLayout.t6 ] ++
     iIncMemTo H4MemLayout.i1 (pcs.phase3e + 9)))
  hUpkH  : PhaseSlice table (pcs.phase3e + 82) (seqEmit (pcs.phase3e + 82)
    [ iStoreImm H4MemLayout.i1 0, iStoreImm H4MemLayout.i2 0,
      iLoadA0 H4MemLayout.i1, iBrEq 8 pcs.phase3f,
      iLoadE H4MemLayout.constZero ])
  hUpk0  : PhaseSlice table (pcs.phase3e + 87) (seqEmit (pcs.phase3e + 87)
    [ iLoadA0 H4MemLayout.i2, iOp opMLoadA0 H4MemLayout.leafVals 1 0, iOp opChERotate 0 0 0 ])
  hUpk1  : PhaseSlice table (pcs.phase3e + 90) (seqEmit (pcs.phase3e + 90)
    [ iLoadA0 H4MemLayout.i2, iOp opMLoadA0 (H4MemLayout.leafVals + 1) 1 0, iOp opChERotate 0 0 0 ])
  hUpk2  : PhaseSlice table (pcs.phase3e + 93) (seqEmit (pcs.phase3e + 93)
    [ iLoadA0 H4MemLayout.i2, iOp opMLoadA0 (H4MemLayout.leafVals + 2) 1 0, iOp opChERotate 0 0 0 ])
  hUpk3  : PhaseSlice table (pcs.phase3e + 96) (seqEmit (pcs.phase3e + 96)
    [ iLoadA0 H4MemLayout.i2, iOp opMLoadA0 (H4MemLayout.leafVals + 3) 1 0, iOp opChERotate 0 0 0 ])
  hUpk4  : PhaseSlice table (pcs.phase3e + 99) (seqEmit (pcs.phase3e + 99)
    [ iLoadA0 H4MemLayout.i2, iOp opMLoadA0 (H4MemLayout.leafVals + 4) 1 0, iOp opChERotate 0 0 0 ])
  hUpkSt : PhaseSlice table (pcs.phase3e + 102) (seqEmit (pcs.phase3e + 102)
    (iStoreIdxE H4MemLayout.cosetBuf H4MemLayout.i1))
  hUpkN  : PhaseSlice table (pcs.phase3e + 104) (seqEmit (pcs.phase3e + 104)
    [ iOp opChStoreA0 H4MemLayout.i1 0 1, iLoadA0 H4MemLayout.i2,
      iOpTo opChStoreA0 H4MemLayout.i2 0 5 (pcs.phase3e + 84) ])

theorem peel_phase3e {pcs : SubPc}
    (h3e : PhaseSlice table pcs.phase3e (emitPhase3e pcs)) :
    Phase3eSlices table pcs := by
  unfold emitPhase3e at h3e
  simp only [List.append_assoc] at h3e
  obtain ⟨hInit, h1⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadE H4MemLayout.constZero, iSetA0 0,
      iOp opMStoreE H4MemLayout.leafVals 1 0, iAddA0 1, iBrEqElse 40 (pcs.phase3e + 5) (pcs.phase3e + 2),
      iLoadY H4MemLayout.constOne, iStoreImm H4MemLayout.t6 3, iStoreImm H4MemLayout.i1 0,
      iStoreImm H4MemLayout.t7 0,
      iLoadA0 H4MemLayout.i1, iBrEq 3 (pcs.phase3e + 82),
      iLoadA0 H4MemLayout.b2NextH, iStoreA0 H4MemLayout.b2HCur, iOp opChStoreA0 H4MemLayout.b2NextH 0 26,
      iLoadA0 H4MemLayout.b2HCur, iOp opMRegLin regA0 7 0, iStoreA0 H4MemLayout.b2PairId,
      iLoadA0 H4MemLayout.i1, iBrEq 2 (pcs.phase3e + 52),
      iLoadE H4MemLayout.b2PairId, iLoadA0 H4MemLayout.t7 ]) h3e
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h1
  obtain ⟨hFullA, h2⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0 ]) h1
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h2
  obtain ⟨hFullB, h3⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0 ]) h2
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h3
  obtain ⟨hFullT, h4⟩ := phaseSlice_seqEmit_split (xs :=
    [ iStoreA0 H4MemLayout.t7, iOp opMRegLin regA0 7 0, iStoreA0 H4MemLayout.t5,
      iLoadA0 H4MemLayout.i1, iBrEq 0 (pcs.phase3e + 47) ]) h3
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h4
  obtain ⟨hB2Mid, h5⟩ := phaseSlice_seqEmit_split h4
  simp only [iB2Call, List.length_append, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h5
  obtain ⟨hB2Fst, h6⟩ := phaseSlice_seqEmit_split h5
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h6
  obtain ⟨hLstP, h7⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadE H4MemLayout.b2PairId, iLoadA0 H4MemLayout.t7 ]) h6
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h7
  obtain ⟨hLst8, h8⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0,
      iOp opMrkLeafR0Even H4MemLayout.leafVals 1 0, iOp opMrkLeafR0Odd H4MemLayout.leafVals 1 0 ]) h7
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h8
  obtain ⟨hLstZ1, h9⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opChGetE0 0 0 0, iOp opChMovIdx 0 0 0, iSetA0 0,
      iOp opChMovA1 0 0 0, iOp opChSetE0 0 0 0 ]) h8
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h9
  obtain ⟨hLstC, h10⟩ := phaseSlice_seqEmit_split h9
  simp only [iCopyReg, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h10
  obtain ⟨hLstZ2, h11⟩ := phaseSlice_seqEmit_split (xs :=
    [ iOp opChPackValPair 0 0 0, iOp opChPackValPair 0 0 0,
      iOp opChPackValPair 0 0 0, iOp opChPackValPair 0 0 0 ]) h10
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h11
  obtain ⟨hB2Lst, h12⟩ := phaseSlice_seqEmit_split h11
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h12
  obtain ⟨hBlkN, h13⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadE H4MemLayout.b2HCur, iStoreE H4MemLayout.t6 ] ++
    iIncMemTo H4MemLayout.i1 (pcs.phase3e + 9)) h12
  simp only [List.length_append, iIncMemTo_len, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h13
  obtain ⟨hUpkH, h14a⟩ := phaseSlice_seqEmit_split (xs :=
    [ iStoreImm H4MemLayout.i1 0, iStoreImm H4MemLayout.i2 0,
      iLoadA0 H4MemLayout.i1, iBrEq 8 pcs.phase3f,
      iLoadE H4MemLayout.constZero ]) h13
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h14a
  obtain ⟨hUpk0, h14b⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.i2, iOp opMLoadA0 H4MemLayout.leafVals 1 0, iOp opChERotate 0 0 0 ]) h14a
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h14b
  obtain ⟨hUpk1, h14c⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.i2, iOp opMLoadA0 (H4MemLayout.leafVals + 1) 1 0, iOp opChERotate 0 0 0 ]) h14b
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h14c
  obtain ⟨hUpk2, h14d⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.i2, iOp opMLoadA0 (H4MemLayout.leafVals + 2) 1 0, iOp opChERotate 0 0 0 ]) h14c
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h14d
  obtain ⟨hUpk3, h14e⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.i2, iOp opMLoadA0 (H4MemLayout.leafVals + 3) 1 0, iOp opChERotate 0 0 0 ]) h14d
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h14e
  obtain ⟨hUpk4, h14⟩ := phaseSlice_seqEmit_split (xs :=
    [ iLoadA0 H4MemLayout.i2, iOp opMLoadA0 (H4MemLayout.leafVals + 4) 1 0, iOp opChERotate 0 0 0 ]) h14e
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at h14
  obtain ⟨hUpkSt, hUpkN⟩ := phaseSlice_seqEmit_split h14
  simp only [iStoreIdxE, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] at hUpkN
  exact ⟨hInit, hFullA, hFullB, hFullT, hB2Mid, hB2Fst, hLstP, hLst8, hLstZ1, hLstC, hLstZ2, hB2Lst, hBlkN,
    hUpkH, hUpk0, hUpk1, hUpk2, hUpk3, hUpk4, hUpkSt, hUpkN⟩

end LeafHashFsm

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
