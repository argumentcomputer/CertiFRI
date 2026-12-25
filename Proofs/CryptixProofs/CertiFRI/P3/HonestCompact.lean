import CryptixProofs.CertiFRI.P3.CompactRoundTrip
import CryptixProofs.CertiFRI.P3.HonestBytesWire
import CryptixProofs.CertiFRI.P3.HonestBytesWireBatch
import CryptixProofs.CertiFRI.P3.VerifyBytesComplete

/-!
# The honest shard proof has the lengths of the compact layout

The compact codec (`Cryptix/CertiFRI/P3/Compact.lean`) writes no length the verifier already knows: every
length is computed from the key (`Key.compactShape`) and from the bitmap and heights already read.
This file shows that the honest shard proof without pinning (`honestShardProofUnpinned`, with the
tensor-batched opening prover `tensorPcsProve` of variable arity and pruned Merkle multi-proofs)
has exactly those lengths (`CompactFits`), so that the compact decoder reads it back
(`decodeCompactV6_encodeCompactV6`).

Besides the checks of the completeness theorems (`shardWitnessOk`, `pcsShapeOkU`, `rankOk`,
`fixedTraceOk`) this takes one runnable check on the system and the witness of the shard,
`compactWitnessOk`:

* every Merkle multi-proof fits the `u32` count of the compact format:
  `(twoAdicity + 1) · numQueries < 2 ^ 32`;
* the fixed trace of every inactive circuit is no taller than the tallest active trace. The
  compact layout computes the height of the first folding domain from the heights of the active
  circuits only (as Rust's `compute_layout` does), while the opening proof folds from the
  tallest committed matrix, which may be the fixed trace of an inactive circuit.

## Main results

* `compactShape_eq`: the compact layout of a key without pinning, in terms of its system;
* `compactFits_honestShardProofUnpinned`: the honest shard proof fits the compact layout.
-/

namespace Cryptix.CertiFRI.P3.HonestCompact

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3.Wire
  Cryptix.CertiFRI.Exec.HonestTensor Cryptix.CertiFRI.P3.HonestWire GoldilocksExt3

/-! ## The runnable check -/

/-- **The check of the compact layout on a shard witness**: the multi-proofs fit a `u32` count,
and no opened inactive fixed trace is taller than every active trace. Every fixed trace of an
inactive circuit is opened at `ζ`, so it is an input of the opening proof and its height counts
towards the first folding domain; the compact layout derives that domain from the active traces
alone. -/
def compactWitnessOk (sys : System Goldilocks Digest) (w : ShardWitness Goldilocks) : Bool :=
  decide ((TwoAdicOps.twoAdicity (F := Goldilocks) + 1) * sys.fri.numQueries < 4294967296) &&
    (List.range sys.circuits.size).all fun ci =>
      w.active.getD ci false || (sys.preprocessedIndices.getD ci none).isNone ||
        decide (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤
          w.logDegrees.foldl max 0)

/-! ## The layout of a key -/

/-- The compact layout a system fixes. -/
def sysCompactShape (sys : System Goldilocks Digest) : CompactShape where
  circuits := (sys.circuits.zipIdx).map fun (c, ci) =>
    { mainWidth := c.mainWidth
      stage2Width := c.stage2Width
      quotientWidth := c.quotientDegree * 3
      preprocessedWidth := c.preprocessedWidth
      hasPreprocessed := (sys.preprocessedIndices.getD ci none).isSome }
  hasPreprocessedCommit := sys.preprocessedCommit.isSome
  logBlowup := sys.fri.logBlowup
  capHeight := 0
  logFinalPolyLen := sys.fri.logFinalPolyLen
  maxLogArity := sys.fri.maxLogArity
  numQueries := sys.fri.numQueries

/-- **The compact layout of a key without pinning is that of its system.** -/
theorem compactShape_eq {key : Key} {sys : System Goldilocks Digest}
    (hs : key.toSystem = some sys) : key.compactShape = sysCompactShape sys := by
  unfold Key.toSystem at hs
  split at hs
  · cases hs
  unfold Key.buildSystem at hs
  split at hs
  · cases hs
  rename_i hcap
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hcap
  have hcommit : ∀ c : Option Digest,
      (match key.preprocessedCommit with
        | none => some none
        | some cap =>
          match cap.toList with
          | [d] => some (some d)
          | _ => none) = some c → c.isSome = key.preprocessedCommit.isSome := by
    intro c hc
    rcases hpc : key.preprocessedCommit with _ | cap
    · rw [hpc] at hc; cases hc; rfl
    · rw [hpc] at hc
      simp only at hc
      split at hc
      · cases hc; rfl
      · cases hc
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hs
  unfold Key.compactShape sysCompactShape
  simp only [hcap, hcommit c hc]
  congr 1
  rw [Array.zipIdx_map]
  simp [Array.map_map, Function.comp_def, KeyCircuit.toCircuit, KeyCircuit.quotientDegree,
    Circuit.quotientDegree]

theorem circuit_sysCompactShape (sys : System Goldilocks Digest) {ci : ℕ}
    (hci : ci < sys.circuits.size) :
    (sysCompactShape sys).circuit ci =
      { mainWidth := (sys.circuits.getD ci default).mainWidth
        stage2Width := (sys.circuits.getD ci default).stage2Width
        quotientWidth := (sys.circuits.getD ci default).quotientDegree * 3
        preprocessedWidth := (sys.circuits.getD ci default).preprocessedWidth
        hasPreprocessed := (sys.preprocessedIndices.getD ci none).isSome } := by
  simp [CompactShape.circuit, sysCompactShape, Array.getD_eq_getD_getElem?, hci]

/-! ## Lists -/

theorem mem_activeIndices {active : Array Bool} {ci : ℕ} :
    ci ∈ activeIndices active ↔ ci < active.size ∧ active.getD ci false = true := by
  simp [activeIndices]

theorem zip_map_zipIdx {β γ δ : Type} (l : List β) (g : β → γ) (h : β × ℕ → δ) :
    (l.map g).zip (l.zipIdx.map h) = l.zipIdx.map fun p => (g p.1, h p) := by
  suffices ∀ k, (l.map g).zip ((l.zipIdx k).map h) = (l.zipIdx k).map fun p => (g p.1, h p) from
    this 0
  induction l with
  | nil => intro k; rfl
  | cons a l ih => intro k; simp [ih]

theorem map_fst_zipIdx {β : Type} (l : List β) (k : ℕ) : (l.zipIdx k).map Prod.fst = l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem zip_map_map' {β γ δ : Type} (l : List β) (g : β → γ) (h : β → δ) :
    (l.map g).zip (l.map h) = l.map fun x => (g x, h x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem filterMap_ite_eq {β γ : Type} (l : List β) (p : β → Bool) (f : β → γ) :
    l.filterMap (fun x => if p x then some (f x) else none) = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : p a <;> simp [hp, ih]

/-! ## The opened rounds -/

section Rounds

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  (commitIn : List (Merkle.Matrix Goldilocks) → Digest)

theorem act_lt {w : ShardWitness Goldilocks} (hw : shardWitnessOk sys w = true) {ci : ℕ}
    (hci : ci ∈ activeIndices w.active) : ci < sys.circuits.size := by
  have hsz : w.active.size = sys.circuits.size := by
    simp only [shardWitnessOk, Bool.and_eq_true, beq_iff_eq] at hw
    exact hw.1.1.1
  exact hsz ▸ (mem_activeIndices.mp hci).1

theorem roundFits_traces (act : List ℕ) (width : ℕ → ℕ)
    (pts : ℕ) (rows : ℕ × ℕ → Array (Array GoldilocksExt3))
    (hrows : ∀ p ∈ act.zipIdx, (rows p).size = pts ∧ ∀ r ∈ rows p, r.size = width p.1) :
    RoundFits (act.map fun ci => (pts, width ci)) (act.zipIdx.map rows).toArray := by
  refine ⟨by simp, fun q hq => ?_⟩
  rw [List.toList_toArray, zip_map_zipIdx, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact hrows p hp

end Rounds
/-! ## Maxima -/

theorem foldl_max_le_iff (l : List ℕ) (c init : ℕ) :
    l.foldl max init ≤ c ↔ init ≤ c ∧ ∀ x ∈ l, x ≤ c := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.max_le, List.mem_cons, forall_eq_or_imp]
    tauto

theorem le_foldl_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) (init : ℕ) : x ≤ l.foldl max init := by
  have h := (foldl_max_le_iff l (l.foldl max init) init).mp le_rfl
  exact h.2 x hx

/-! ## The folding schedule -/

theorem aritiesOk_of (sh : CompactShape) :
    ∀ (l : List ℕ) (m : ℕ), (∀ a ∈ l, 1 ≤ a ∧ a ≤ sh.maxLogArity) →
      l.sum + (sh.logBlowup + sh.logFinalPolyLen) = m → sh.aritiesOk m l = true
  | [], m, _, hm => by simp [CompactShape.aritiesOk] at hm ⊢; omega
  | a :: l, m, h, hm => by
    have ha := h a List.mem_cons_self
    simp only [List.sum_cons] at hm
    simp only [CompactShape.aritiesOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨ha.1, ha.2⟩, by omega⟩,
      aritiesOk_of sh l (m - a) (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by omega)⟩

/-! ## The shape of the claims -/

section Shape

variable {sys : System Goldilocks Digest} {w : ShardWitness Goldilocks}

theorem getElem?_zipIdx_map {β γ : Type} (l : List β) (f : β × ℕ → γ) (i : ℕ) :
    (l.zipIdx.map f)[i]? = l[i]?.map fun a => f (a, i) := by
  simp [List.getElem?_map, List.getElem?_zipIdx, Function.comp_def]

/-- The fixed shapes are one per circuit with a fixed trace, of its fixed width. -/
theorem fixedShapes_width (act : List ℕ) (lds : Array ℕ) :
    (fixedShapes sys act lds).map (·.width) =
      (fixedCircuits sys).map fun ci => (sys.circuits.getD ci default).preprocessedWidth := by
  unfold fixedShapes fixedCircuits
  rw [← filterMap_ite_eq, List.map_filterMap]
  congr 1
  funext ci
  cases h : (sys.preprocessedIndices.getD ci none) with
  | none => simp
  | some v =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
    split <;> rfl

theorem fixedMatsF_eq (T : FixedTrace Goldilocks) :
    fixedMatsF starkModel sys T = (fixedCircuits sys).map fun ci =>
      matrixMap (baseOf starkModel) (fixedMatrix starkModel sys.fri.logBlowup T ci
        (sys.circuits.getD ci default).preprocessedWidth) := by
  unfold fixedMatsF fixedMats fixedCircuits
  rw [List.map_filterMap, ← filterMap_ite_eq]
  congr 1
  funext ci
  cases (sys.preprocessedIndices.getD ci none) <;> simp

/-- **The rows of the committed data have the widths of the matrices of `starkShape`.** -/
theorem row_size_shardCommitted (T : FixedTrace Goldilocks) (P : ShardPolys Fp3Model)
    (βK γK acc αK : Fp3Model) {b mi : ℕ} {m : MatrixShape}
    (hm : ((starkShape sys 3 w.active w.logDegrees).getD b [])[mi]? = some m) (i : ℕ) :
    ((shardCommitted starkModel sys T w P βK γK acc αK).row b mi i).size = m.width := by
  have hdflt : ∀ {l : List (Merkle.Matrix Goldilocks)} {M : Merkle.Matrix Goldilocks},
      l[mi]? = some M → (l.getD mi ⟨0, 0, fun _ => #[]⟩).row = M.row := by
    intro l M h
    rw [List.getD_eq_getElem?_getD, h, Option.getD_some]
  have htrace : ∀ (width : ℕ → ℕ) (np : ℕ) (cols : ℕ → ℕ → Polynomial Fp3Model)
      (mats : List (Merkle.Matrix Goldilocks)),
      mats = (activeIndices w.active).zipIdx.map (fun (ci, pos) =>
        ldeMatrix starkModel sys.fri.logBlowup (w.logDegrees.getD pos 0) (width ci) (cols pos)) →
      (traceShapes (activeIndices w.active) w.logDegrees width np)[mi]? = some m →
      ((mats.getD mi ⟨0, 0, fun _ => #[]⟩).row i).size = m.width := by
    intro width np cols mats hmats h
    unfold traceShapes at h
    rw [getElem?_zipIdx_map] at h
    rcases hci : (activeIndices w.active)[mi]? with _ | ci
    · rw [hci] at h; cases h
    · rw [hci] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hM : mats[mi]? = some (ldeMatrix starkModel sys.fri.logBlowup
          (w.logDegrees.getD mi 0) (width ci) (cols mi)) := by
        rw [hmats, getElem?_zipIdx_map, hci]; rfl
      rw [hdflt hM]
      simp [ldeMatrix]
  unfold starkShape at hm
  rcases b with _ | _ | _ | b
  · simp only [List.cons_append, List.getD_cons_zero] at hm
    exact htrace (fun ci => (sys.circuits.getD ci default).mainWidth) 2 P.main _ rfl hm
  · simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] at hm
    exact htrace (fun ci => (sys.circuits.getD ci default).stage2Width) 2
      (P.stage2 βK γK acc) _ rfl hm
  · simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] at hm
    exact htrace (fun ci => (sys.circuits.getD ci default).quotientDegree * 3) 1
      (P.quotient βK γK acc αK) _ rfl hm
  · rcases hpc : sys.preprocessedCommit with _ | c
    · rw [hpc] at hm; simp at hm
    · rw [hpc] at hm
      rcases b with _ | b
      · simp only [List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getD_cons_zero] at hm
        have hw := congrArg (·[mi]?) (fixedShapes_width (sys := sys) (activeIndices w.active)
          w.logDegrees)
        simp only [List.getElem?_map, hm, Option.map_some] at hw
        rcases hfc : (fixedCircuits sys)[mi]? with _ | ci
        · rw [hfc] at hw; cases hw
        · rw [hfc, Option.map_some, Option.some.injEq] at hw
          have hM : (fixedMatsF starkModel sys T)[mi]? = some
              (matrixMap (baseOf starkModel) (fixedMatrix starkModel sys.fri.logBlowup T ci
                (sys.circuits.getD ci default).preprocessedWidth)) := by
            rw [fixedMatsF_eq, List.getElem?_map, hfc]; rfl
          show (((fixedMatsF starkModel sys T).getD mi ⟨0, 0, fun _ => #[]⟩).row i).size = _
          rw [hdflt hM, hw]
          simp [matrixMap, fixedMatrix]
      · simp at hm

end Shape
/-! ## The opening proof -/

/-- **The opening proof has the lengths of the compact layout**, for the bitmap `active` and the
log heights `lds` of the proof. -/
structure CompactFriFits (sh : CompactShape) (active : Array Bool) (lds : Array ℕ)
    (f : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    Prop where
  rounds : f.commitPhaseOpenings.size < 256
  arity_lt : ∀ s ∈ f.commitPhaseOpenings, s.logArity < 256
  arities : sh.aritiesOk (lds.foldl max 0 + sh.ldeShift + sh.logBlowup)
    (f.commitPhaseOpenings.toList.map (·.logArity)) = true
  commits : f.commitPhaseCommits.size = f.commitPhaseOpenings.size
  pows : f.commitPowWitnesses.size = f.commitPhaseOpenings.size
  finalPoly : f.finalPoly.size = 2 ^ sh.logFinalPolyLen
  inputs_size : (sh.batchWidths active).length = f.inputOpenings.size
  inputs : ∀ q ∈ (sh.batchWidths active).zip f.inputOpenings.toList,
    q.2.openedValues.size = sh.numQueries ∧
      (∀ rows ∈ q.2.openedValues, q.1.length = rows.size ∧
        ∀ wr ∈ q.1.zip rows.toList, wr.2.size = wr.1) ∧
      q.2.openingProof.siblingHashes.size < 4294967296
  steps : ∀ s ∈ f.commitPhaseOpenings,
    s.siblingValues.size = sh.numQueries ∧
      (∀ v ∈ s.siblingValues, v.size = 2 ^ s.logArity - 1) ∧
      s.openingProof.siblingHashes.size < 4294967296

/-- The opened rounds of a proof and its opening proof fit the layout: the proof fits. -/
theorem compactFits_of {sh : CompactShape} {p : ShardProof} (hcap : sh.capHeight = 0)
    (hactive : p.active.size = sh.circuits.size)
    (hact : (activeIndices p.active).isEmpty = false)
    (hlds : p.logDegrees.size = (activeIndices p.active).length)
    (hlt : ∀ k ∈ p.logDegrees, k < 256)
    (haccs : p.intermediateAccumulators.size = (activeIndices p.active).length)
    (h1 : RoundFits (sh.stage1Shapes (activeIndices p.active)) p.stage1Opened)
    (h2 : RoundFits (sh.stage2Shapes (activeIndices p.active)) p.stage2Opened)
    (h3 : RoundFits (sh.quotientShapes (activeIndices p.active)) p.quotientOpened)
    (h4 : if sh.hasPreprocessedCommit then
      RoundFits (sh.preprocessedShapes p.active) p.preprocessedOpened
    else p.preprocessedOpened = #[])
    (hf : CompactFriFits sh p.active p.logDegrees p.openingProof) : CompactFits sh p :=
  ⟨hcap, hactive, hact, hlds, hlt, haccs, h1, h2, h3, h4, hf.rounds, hf.arity_lt, hf.arities,
    hf.commits, hf.pows, hf.finalPoly, hf.inputs_size, hf.inputs, hf.steps⟩

section Fri

variable {sys : System Goldilocks Digest} {w : ShardWitness Goldilocks}

theorem twoAdicity_eq : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl

/-- The batch widths of the layout of a system are the widths of `starkShape`. -/
theorem batchWidths_eq (hw : shardWitnessOk sys w = true) :
    (sysCompactShape sys).batchWidths w.active =
      (starkShape sys 3 w.active w.logDegrees).map (·.map (·.width)) := by
  have hlt : ∀ ci ∈ activeIndices w.active, ci < sys.circuits.size := fun ci h => act_lt sys hw h
  have htr : ∀ (g : CompactCircuit → ℕ) (g' : Circuit Goldilocks → ℕ),
      (∀ ci < sys.circuits.size, g ((sysCompactShape sys).circuit ci) =
        g' (sys.circuits.getD ci default)) → ∀ np,
      (activeIndices w.active).map (fun ci => g ((sysCompactShape sys).circuit ci)) =
        (traceShapes (activeIndices w.active) w.logDegrees
          (fun ci => g' (sys.circuits.getD ci default)) np).map (·.width) := by
    intro g g' hg np
    unfold traceShapes
    rw [List.map_map]
    conv_lhs => rw [← map_fst_zipIdx (activeIndices w.active) 0]
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    have := hlt p.1 (List.fst_mem_of_mem_zipIdx hp)
    simp [hg p.1 this]
  have hmask : (sysCompactShape sys).stage2Mask = false := rfl
  have hrand : (sysCompactShape sys).quotientRandomizer = none := rfl
  have hpc : (sysCompactShape sys).hasPreprocessedCommit = sys.preprocessedCommit.isSome := rfl
  unfold CompactShape.batchWidths starkShape
  simp only [CompactShape.stage1Shapes, CompactShape.stage2Shapes, CompactShape.quotientShapes,
    hmask, hrand, hpc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.map_map, Function.comp_def, List.cons_append, List.nil_append, List.map_cons]
  rw [htr (fun c => c.mainWidth) (fun c => c.mainWidth)
      (fun ci h => by rw [circuit_sysCompactShape sys h]) 2,
    htr (fun c => c.stage2Width) (fun c => c.stage2Width)
      (fun ci h => by rw [circuit_sysCompactShape sys h]) 2,
    htr (fun c => c.quotientWidth) (fun c => c.quotientDegree * 3)
      (fun ci h => by rw [circuit_sysCompactShape sys h]) 1]
  simp only [List.cons.injEq, true_and]
  rcases hpc' : sys.preprocessedCommit with _ | c
  · simp
  · simp only [Option.isSome_some, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq,
      and_true]
    rw [fixedShapes_width]
    unfold CompactShape.preprocessedShapes fixedCircuits
    have hcsz : (sysCompactShape sys).circuits.size = sys.circuits.size := by
      simp [sysCompactShape]
    rw [List.map_filterMap, ← filterMap_ite_eq, hcsz]
    refine List.filterMap_congr rfl fun ci hci => ?_
    have hci' := List.mem_range.mp hci
    rw [circuit_sysCompactShape sys hci']
    cases (sys.preprocessedIndices.getD ci none).isSome <;> rfl

end Fri

/-! ## The honest opening proof -/

section Honest

variable {sys : System Goldilocks Digest} {w : ShardWitness Goldilocks}

theorem getD_le_foldl_max (lds : Array ℕ) (pos : ℕ) : lds.getD pos 0 ≤ lds.foldl max 0 := by
  rw [← Array.foldl_toList]
  rw [Array.getD_eq_getD_getElem?]
  rcases h : lds[pos]? with _ | k
  · exact Nat.zero_le _
  · exact le_foldl_max (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)) 0

/-- Every matrix of `starkShape` is no taller than the tallest active trace, when every inactive
fixed trace is no taller (`compactWitnessOk`). -/
theorem logDegree_le_of_mem (hc : compactWitnessOk sys w = true) {m : MatrixShape}
    (hm : m ∈ (starkShape sys 3 w.active w.logDegrees).flatten) :
    m.logDegree ≤ w.logDegrees.foldl max 0 := by
  have htr : ∀ (width : ℕ → ℕ) (np : ℕ),
      m ∈ traceShapes (activeIndices w.active) w.logDegrees width np →
      m.logDegree ≤ w.logDegrees.foldl max 0 := by
    intro width np h
    unfold traceShapes at h
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
    exact getD_le_foldl_max _ _
  obtain ⟨mats, hmats, hm⟩ := List.mem_flatten.mp hm
  unfold starkShape at hmats
  simp only [List.cons_append, List.mem_cons] at hmats
  rcases hmats with rfl | rfl | rfl | hfix
  · exact htr _ _ hm
  · exact htr _ _ hm
  · exact htr _ _ hm
  · rcases hpc : sys.preprocessedCommit with _ | c
    · rw [hpc] at hfix; simp at hfix
    · rw [hpc] at hfix
      simp only [List.nil_append, List.mem_singleton] at hfix
      subst hfix
      unfold fixedShapes at hm
      obtain ⟨ci, hci, hsome⟩ := List.mem_filterMap.mp hm
      split at hsome
      · cases hsome
      · rename_i hnone
        split at hsome
        · cases hsome; exact getD_le_foldl_max _ _
        · rename_i hidx
          cases hsome
          simp only [compactWitnessOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hc
          rcases hc.2 ci hci with (hact | hn) | hle
          · exfalso
            have : ci ∈ activeIndices w.active := by
              rw [mem_activeIndices]
              refine ⟨?_, hact⟩
              by_contra hlt
              simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]
                at hact
            exact absurd (List.isSome_idxOf?.mpr this) (by simp [hidx])
          · exact absurd hn hnone
          · exact hle

/-- **The first folding domain is the extension of the tallest active trace.** -/
theorem logMaxHeight_eq (hw : shardWitnessOk sys w = true) (hc : compactWitnessOk sys w = true) :
    logMaxHeight sys.fri.logBlowup (starkShape sys 3 w.active w.logDegrees) =
      w.logDegrees.foldl max 0 + sys.fri.logBlowup := by
  simp only [shardWitnessOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hw
  obtain ⟨⟨⟨-, hne⟩, hsize⟩, -⟩ := hw
  have hmem : ∀ pos < (activeIndices w.active).length,
      (⟨w.logDegrees.getD pos 0,
        (sys.circuits.getD ((activeIndices w.active)[pos]!) default).mainWidth, 2⟩ :
        MatrixShape) ∈ (starkShape sys 3 w.active w.logDegrees).flatten := by
    intro pos hpos
    refine List.mem_flatten.mpr ⟨_, List.mem_cons_self, ?_⟩
    unfold traceShapes
    refine List.mem_map.mpr ⟨((activeIndices w.active)[pos], pos), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simp [hpos]
    · simp [hpos]
  apply Nat.le_antisymm
  · unfold logMaxHeight
    refine foldr_max_le fun x hx => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    have := logDegree_le_of_mem hc hm
    omega
  · have h0 : sys.fri.logBlowup ≤ logMaxHeight sys.fri.logBlowup
        (starkShape sys 3 w.active w.logDegrees) := by
      have hp : 0 < (activeIndices w.active).length := List.length_pos_iff.mpr hne
      exact (Nat.le_add_left _ _).trans (le_logMaxHeight (lb := sys.fri.logBlowup) (hmem 0 hp))
    have hk : w.logDegrees.foldl max 0 ≤ logMaxHeight sys.fri.logBlowup
        (starkShape sys 3 w.active w.logDegrees) - sys.fri.logBlowup := by
      rw [← Array.foldl_toList, foldl_max_le_iff]
      refine ⟨Nat.zero_le _, fun k hk => ?_⟩
      obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem hk
      have hpos' : pos < (activeIndices w.active).length := by
        simp only [Array.length_toList] at hpos; omega
      have := le_logMaxHeight (lb := sys.fri.logBlowup) (hmem pos hpos')
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hpos),
        Option.getD_some] at this
      simp only [Array.getElem_toList]
      omega
    omega

end Honest
/-! ## The honest proof fits the layout -/


section Fits

variable {sys : System Goldilocks Digest} {w : ShardWitness Goldilocks}

theorem forall_mem_zip_map_ofFn {α γ β : Type} (l : List α) (f : α → γ) {n : ℕ} (g : Fin n → β)
    (hl : l.length = n) {R : γ × β → Prop}
    (h : ∀ i (hi : i < l.length), R (f l[i], g ⟨i, hl ▸ hi⟩)) :
    ∀ q ∈ (l.map f).zip (Array.ofFn g).toList, R q := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  simp only [List.length_zip, List.length_map, Array.length_toList, Array.size_ofFn] at hi
  have hi' : i < l.length := by omega
  simp only [List.getElem_zip, List.getElem_map, Array.getElem_toList, Array.getElem_ofFn]
  exact h i hi'

/-- An input opening of the honest opening proof on the committed data of a shard has the
lengths of the compact layout. -/
theorem inputOpening_fits (T : FixedTrace Goldilocks) (P : ShardPolys Fp3Model)
    (βK γK acc αK : Fp3Model)
    (hlog : logMaxHeight sys.fri.logBlowup (starkShape sys 3 w.active w.logDegrees) ≤ 32)
    (hq32 : (32 + 1) * sys.fri.numQueries < 4294967296)
    (H1 : MerkleHasher Goldilocks Digest) (idx : Array ℕ) (b : ℕ)
    (hb : b < (starkShape sys 3 w.active w.logDegrees).length) :
    let o : BatchOpening Goldilocks (PrunedPaths Digest) :=
      inputOpeningH (HonestMmcs.pruned H1) sys.fri (starkShape sys 3 w.active w.logDegrees)
        (shardCommitted starkModel sys T w P βK γK acc αK) idx b
    o.openedValues.size = (sysCompactShape sys).numQueries ∧
      (∀ rows ∈ o.openedValues,
        ((starkShape sys 3 w.active w.logDegrees)[b].map (·.width)).length = rows.size ∧
        ∀ wr ∈ ((starkShape sys 3 w.active w.logDegrees)[b].map (·.width)).zip rows.toList,
          wr.2.size = wr.1) ∧
      o.openingProof.siblingHashes.size < 4294967296 := by
  intro o
  have hg : (starkShape sys 3 w.active w.logDegrees).getD b [] =
      (starkShape sys 3 w.active w.logDegrees)[b] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  refine ⟨?_, fun rows hrows => ?_, ?_⟩
  · show ((inputIndices _ _ _ _).map _).size = _
    simp [inputIndices, sysCompactShape]
  · have hrows' : rows ∈ (inputIndices sys.fri (starkShape sys 3 w.active w.logDegrees) idx b).map
        (Merkle.rowsAt (HonestProver.inputMatrices sys.fri
          (starkShape sys 3 w.active w.logDegrees)
          (shardCommitted starkModel sys T w P βK γK acc αK) b)) := hrows
    obtain ⟨j, -, rfl⟩ := Array.mem_map.mp hrows'
    have hlen : ((starkShape sys 3 w.active w.logDegrees)[b].map (·.width)).length =
        (Merkle.rowsAt (HonestProver.inputMatrices sys.fri (starkShape sys 3 w.active w.logDegrees)
          (shardCommitted starkModel sys T w P βK γK acc αK) b) j).size := by
      rw [Merkle.size_rowsAt, HonestProver.inputMatrices]
      simp only [List.length_map, List.length_zipIdx, hg]
    refine ⟨hlen, fun wr hwr => ?_⟩
    rw [Merkle.toList_rowsAt, HonestProver.inputMatrices, List.map_map, ← hg,
      zip_map_zipIdx, List.mem_map] at hwr
    obtain ⟨⟨m, mi⟩, hmem, rfl⟩ := hwr
    have hm : ((starkShape sys 3 w.active w.logDegrees).getD b [])[mi]? = some m :=
      List.mem_zipIdx_iff_getElem?.mp hmem
    exact row_size_shardCommitted T P βK γK acc αK hm _
  · show (prunedProofOf H1 (HonestProver.inputMatrices sys.fri
        (starkShape sys 3 w.active w.logDegrees)
        (shardCommitted starkModel sys T w P βK γK acc αK) b)
        (inputIndices sys.fri (starkShape sys 3 w.active w.logDegrees) idx b)).siblingHashes.size <
      4294967296
    refine Nat.lt_of_le_of_lt (siblingHashes_size_le H1 _ _) ?_
    rw [HonestProver.dimsOf_inputMatrices, inputIndices, Array.size_ofFn]
    have hh := (maxLogHeight_batchDims_le b).trans hlog
    calc Merkle.maxLogHeight (batchDims sys.fri.logBlowup
          ((starkShape sys 3 w.active w.logDegrees).getD b [])).toList * sys.fri.numQueries
        ≤ 32 * sys.fri.numQueries := Nat.mul_le_mul_right _ hh
      _ < 4294967296 := by omega

/-- A folding round of the honest opening proof has the lengths of the compact layout. -/
theorem roundOpening_fits {shape : ClaimShape}
    (hlog : logMaxHeight sys.fri.logBlowup shape ≤ 32)
    (hq32 : (32 + 1) * sys.fri.numQueries < 4294967296)
    (H2 : MerkleHasher GoldilocksExt3 Digest) (arities : List ℕ)
    (wf : WellFormed starkModel.toFieldModel sys.fri shape) (wc : Committed Goldilocks Fp3Model)
    (points values : Array GoldilocksExt3) (ch : TensorChallenges GoldilocksExt3) (i : ℕ) :
    let st : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest) :=
      roundOpeningM starkModel.toFieldModel sys.fri shape arities wf (HonestMmcs.pruned H2) wc
        points values ch i
    st.siblingValues.size = (sysCompactShape sys).numQueries ∧
      (∀ v ∈ st.siblingValues, v.size = 2 ^ st.logArity - 1) ∧
      st.openingProof.siblingHashes.size < 4294967296 := by
  intro st
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · show (Array.ofFn _).size = _
    rw [Array.size_ofFn]; rfl
  · have hv' : v ∈ (Array.ofFn fun t : Fin sys.fri.numQueries =>
        siblingsM starkModel.toFieldModel sys.fri shape arities wf
          (wordM starkModel.toFieldModel sys.fri shape arities wf wc points values ch.schedule
            ch.betas i) i (ch.indices.getD t.val 0)) := hv
    obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hv'
    simp [siblingsM, st, roundOpeningM]
  · show (prunedProofOf H2 [roundMatrixMulti starkModel.toFieldModel sys.fri shape arities wf
        (wordM starkModel.toFieldModel sys.fri shape arities wf wc points values ch.schedule
          ch.betas i) i] (Array.ofFn fun t : Fin sys.fri.numQueries =>
        ch.indices.getD t.val 0 >>> cumLogArity arities (i + 1))).siblingHashes.size < 4294967296
    refine Nat.lt_of_le_of_lt (siblingHashes_size_le H2 _ _) ?_
    rw [Merkle.maxLogHeight_dimsOf_singleton, Array.size_ofFn]
    have hh : logMaxHeight sys.fri.logBlowup shape - cumLogArity arities (i + 1) ≤ 32 :=
      (Nat.sub_le _ _).trans hlog
    calc (logMaxHeight sys.fri.logBlowup shape - cumLogArity arities (i + 1)) *
          sys.fri.numQueries ≤ 32 * sys.fri.numQueries := Nat.mul_le_mul_right _ hh
      _ < 4294967296 := by omega

theorem compactFriFits_honestMulti (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys 3 w = true) (hc : compactWitnessOk sys w = true)
    (hiff : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    (H1 : MerkleHasher Goldilocks Digest) (H2 : MerkleHasher GoldilocksExt3 Digest)
    {σ : Type} (chal : Challenger σ Goldilocks GoldilocksExt3 Digest) (grind : σ → ℕ → Goldilocks)
    (s : σ) (T : FixedTrace Goldilocks) (P : ShardPolys Fp3Model) (βK γK acc αK : Fp3Model)
    (shape : ClaimShape) (wf : WellFormed starkModel.toFieldModel sys.fri shape)
    (hS : shape = starkShape sys 3 w.active w.logDegrees) (points values : Array GoldilocksExt3) :
    CompactFriFits (sysCompactShape sys) w.active w.logDegrees
      (honestProofTensorMulti starkModel.toFieldModel sys.fri shape wf (HonestMmcs.pruned H1)
        (HonestMmcs.pruned H2) chal s (shardCommitted starkModel sys T w P βK γK acc αK) points
        values grind) := by
  subst hS
  have hpcs' := hpcs
  simp only [pcsShapeOkU, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    decide_eq_true_eq] at hpcs'
  obtain ⟨⟨⟨⟨hq0, ha0⟩, hfin⟩, hlog⟩, -⟩ := hpcs'
  rw [twoAdicity_eq] at hlog
  have hc' := hc
  simp only [compactWitnessOk, Bool.and_eq_true, decide_eq_true_eq] at hc'
  rw [twoAdicity_eq] at hc'
  have hq32 := hc'.1
  have hn := logMaxHeight_eq hw hc
  have hne : (starkShape sys 3 w.active w.logDegrees).flatten ≠ [] := by
    intro h
    have h0 := List.flatten_eq_nil_iff.mp h _ List.mem_cons_self
    exact ne_nil_of_mem_starkShape (sys := sys) hiff hw 3 _ List.mem_cons_self h0
  have hvalid := scheduleValid_scheduleOfShape (Nat.pos_of_ne_zero ha0) hne hfin
  simp only [scheduleValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hvalid
  obtain ⟨⟨hbounds, hsum⟩, -⟩ := hvalid
  simp only [FriParams.logFinalHeight] at hsum
  have hA := (length_scheduleOfShape_le sys.fri (starkShape sys 3 w.active w.logDegrees)).trans
    hlog
  have hget : ∀ i : Fin (scheduleOfShape sys.fri (starkShape sys 3 w.active w.logDegrees)).length,
      (scheduleOfShape sys.fri (starkShape sys 3 w.active w.logDegrees)).getD i.val 1 =
        (scheduleOfShape sys.fri (starkShape sys 3 w.active w.logDegrees))[i.val]'i.isLt := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  unfold honestProofTensorMulti honestProofTensorWithSchedule
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · erw [Array.size_ofFn]; omega
  · intro st hst
    obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hst
    show (scheduleOfShape sys.fri _).getD i.val 1 < 256
    rw [hget i]
    have := List.le_sum_of_mem (List.getElem_mem i.isLt)
    omega
  · have hl : (Array.ofFn fun i : Fin (scheduleOfShape sys.fri
        (starkShape sys 3 w.active w.logDegrees)).length =>
        roundOpeningM starkModel.toFieldModel sys.fri (starkShape sys 3 w.active w.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys 3 w.active w.logDegrees)) wf
          (HonestMmcs.pruned H2) (shardCommitted starkModel sys T w P βK γK acc αK) points values
          (honestChallengesM starkModel.toFieldModel sys.fri
            (starkShape sys 3 w.active w.logDegrees)
            (scheduleOfShape sys.fri (starkShape sys 3 w.active w.logDegrees)) wf
            (HonestMmcs.pruned H2) chal s (shardCommitted starkModel sys T w P βK γK acc αK)
            points values grind) i.val).toList.map (·.logArity) =
        scheduleOfShape sys.fri (starkShape sys 3 w.active w.logDegrees) := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, Array.getElem_toList, Array.getElem_ofFn]
      exact hget ⟨i, h2⟩
    erw [hl]
    refine aritiesOk_of _ _ _ (fun a ha => hbounds a ha) ?_
    simp only [sysCompactShape]
    omega
  · erw [commitRunM, size_commits, Array.size_ofFn]
  · erw [commitRunM, size_witnesses, Array.size_ofFn]
  · erw [finalPolyM, Array.size_ofFn]; rfl
  · erw [batchWidths_eq hw, Array.size_ofFn, List.length_map]
  · rw [batchWidths_eq hw]
    refine forall_mem_zip_map_ofFn _ _ _ (by simp) (R := fun (q : List ℕ × BatchOpening Goldilocks (PrunedPaths Digest)) =>
      q.2.openedValues.size = (sysCompactShape sys).numQueries ∧
        (∀ rows ∈ q.2.openedValues, q.1.length = rows.size ∧
          ∀ wr ∈ q.1.zip rows.toList, wr.2.size = wr.1) ∧
        q.2.openingProof.siblingHashes.size < 4294967296) fun i hi => ?_
    exact inputOpening_fits T P βK γK acc αK hlog hq32 H1 _ i hi
  · intro st hst
    obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hst
    exact roundOpening_fits hlog hq32 H2 _ wf _ points values _ i.val

end Fits
/-! ## The honest shard proof -/

section Proof

variable {sys : System Goldilocks Digest} {w : ShardWitness Goldilocks}

theorem compactFriFits_tensorPcsProve (hw : shardWitnessOk sys w = true)
    (hpcs : pcsShapeOkU sys 3 w = true) (hc : compactWitnessOk sys w = true)
    (hiff : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    (H1 : MerkleHasher Goldilocks Digest) (H2 : MerkleHasher GoldilocksExt3 Digest)
    {σ : Type} (chal : Challenger σ Goldilocks GoldilocksExt3 Digest) (grind : σ → ℕ → Goldilocks)
    (s : σ) (T : FixedTrace Goldilocks) (P : ShardPolys Fp3Model) (βK γK acc αK : Fp3Model)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest))
    (hcl : claimShape claims = starkShape sys 3 w.active w.logDegrees) :
    CompactFriFits (sysCompactShape sys) w.active w.logDegrees
      (tensorPcsProve starkModel true (HonestMmcs.pruned H1) (HonestMmcs.pruned H2) chal grind s
        sys.fri (shardCommitted starkModel sys T w P βK γK acc αK) claims) := by
  have hlog : logMaxHeight sys.fri.logBlowup (claimShape claims) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks) := by
    rw [hcl]
    simp only [pcsShapeOkU, Bool.and_eq_true, decide_eq_true_eq] at hpcs
    exact hpcs.1.2
  unfold tensorPcsProve
  split
  · exact compactFriFits_honestMulti hw hpcs hc hiff H1 H2 chal grind s T P βK γK acc αK _ _ hcl _ _
  · contradiction

/-- The opened rounds of the honest skeleton fit the layout of a key, given that its opening proof
does. -/
theorem compactFits_shardSkeleton {key : Key} (hs : key.toSystem = some sys)
    (hw : shardWitnessOk sys w = true) (hwire : shardWitnessWireOk w = true)
    (hiff : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    (T : FixedTrace Goldilocks) (commitIn : List (Merkle.Matrix Goldilocks) → Digest)
    (P : ShardPolys Fp3Model) (βK γK acc αK zK : Fp3Model) (stage2 quot : Digest)
    (op : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hop : CompactFriFits (sysCompactShape sys) w.active w.logDegrees op) :
    CompactFits key.compactShape
      (shardSkeleton starkModel sys T commitIn w P βK γK acc αK zK stage2 quot op) := by
  rw [compactShape_eq hs]
  have hw' := hw
  simp only [shardWitnessOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hw'
  obtain ⟨⟨⟨hsz, hne⟩, hlds⟩, -⟩ := hw'
  have hlt : ∀ ci ∈ activeIndices w.active, ci < sys.circuits.size := fun ci h => act_lt sys hw h
  have hshapes : ∀ (g : CompactCircuit → ℕ × ℕ) (g' : Circuit Goldilocks → ℕ × ℕ),
      (∀ ci < sys.circuits.size, g ((sysCompactShape sys).circuit ci) =
        g' (sys.circuits.getD ci default)) →
      (activeIndices w.active).map (fun ci => g ((sysCompactShape sys).circuit ci)) =
        (activeIndices w.active).map (fun ci => g' (sys.circuits.getD ci default)) :=
    fun g g' hg => List.map_congr_left fun ci hci => hg ci (hlt ci hci)
  refine compactFits_of rfl ?_ ?_ hlds ?_ ?_ ?_ ?_ ?_ ?_ hop
  · show w.active.size = (sysCompactShape sys).circuits.size
    simp [sysCompactShape, hsz]
  · show (activeIndices w.active).isEmpty = false
    simpa using hne
  · simp only [shardWitnessWireOk, Bool.and_eq_true] at hwire
    have h := hwire.1.2
    simp only [vecOk, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, byteOk,
      decide_eq_true_eq] at h
    exact h.2
  · simp [shardSkeleton]
  · show RoundFits ((activeIndices w.active).map fun ci =>
      (((sysCompactShape sys).circuit ci).mainPoints, ((sysCompactShape sys).circuit ci).mainWidth))
      _
    rw [hshapes (fun c => (c.mainPoints, c.mainWidth))
      (fun c => (2, c.mainWidth)) (fun ci h => by rw [circuit_sysCompactShape sys h])]
    refine roundFits_traces _ _ 2 _ fun p _ => ?_
    obtain ⟨ci, pos⟩ := p
    refine ⟨rfl, fun r hr => ?_⟩
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [openRow]
  · show RoundFits ((activeIndices w.active).map (fun ci =>
      (2, ((sysCompactShape sys).circuit ci).stage2Width)) ++ []) _
    rw [List.append_nil, hshapes (fun c => (2, c.stage2Width))
      (fun c => (2, c.stage2Width)) (fun ci h => by rw [circuit_sysCompactShape sys h])]
    refine roundFits_traces _ _ 2 _ fun p _ => ?_
    obtain ⟨ci, pos⟩ := p
    refine ⟨rfl, fun r hr => ?_⟩
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [openRow]
  · show RoundFits ((activeIndices w.active).map (fun ci =>
      (1, ((sysCompactShape sys).circuit ci).quotientWidth)) ++ []) _
    rw [List.append_nil, hshapes (fun c => (1, c.quotientWidth))
      (fun c => (1, c.quotientDegree * 3)) (fun ci h => by rw [circuit_sysCompactShape sys h])]
    refine roundFits_traces _ _ 1 _ fun p _ => ?_
    obtain ⟨ci, pos⟩ := p
    refine ⟨rfl, fun r hr => ?_⟩
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    simp [openRow, show ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 from rfl]
  · show if sys.preprocessedCommit.isSome then
      RoundFits ((sysCompactShape sys).preprocessedShapes w.active)
        (fixedOpened starkModel sys T w zK)
      else fixedOpened starkModel sys T w zK = #[]
    rcases hpc : sys.preprocessedCommit with _ | c
    · have hfc : fixedCircuits sys = [] := hiff.mp (by rw [hpc]; rfl)
      simp [fixedOpened, hfc]
    · simp only [Option.isSome_some, ↓reduceIte]
      have hps : (sysCompactShape sys).preprocessedShapes w.active =
          (fixedCircuits sys).map fun ci =>
            (if w.active.getD ci false then 2 else 1,
              (sys.circuits.getD ci default).preprocessedWidth) := by
        unfold CompactShape.preprocessedShapes fixedCircuits
        have hcsz : (sysCompactShape sys).circuits.size = sys.circuits.size := by
          simp [sysCompactShape]
        rw [← filterMap_ite_eq, hcsz]
        refine List.filterMap_congr rfl fun ci hci => ?_
        rw [circuit_sysCompactShape sys (List.mem_range.mp hci)]
        rfl
      rw [hps]
      unfold fixedOpened
      refine ⟨by simp, fun q hq => ?_⟩
      rw [List.toList_toArray, zip_map_map', List.mem_map] at hq
      obtain ⟨ci, hci, rfl⟩ := hq
      have hci' : ci < sys.circuits.size := by
        unfold fixedCircuits at hci
        exact List.mem_range.mp (List.mem_filter.mp hci).1
      simp only
      split
      · rename_i pos hidx
        have hmem : ci ∈ activeIndices w.active :=
          List.isSome_idxOf?.mp (by rw [hidx]; rfl)
        rw [(mem_activeIndices.mp hmem).2]
        refine ⟨rfl, fun r hr => ?_⟩
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp [openRow]
      · rename_i hidx
        have hnot : ci ∉ activeIndices w.active := List.idxOf?_eq_none_iff.mp hidx
        have hf : w.active.getD ci false = false := by
          by_contra hc
          exact hnot (mem_activeIndices.mpr ⟨hsz ▸ hci', by simpa using hc⟩)
        rw [hf]
        refine ⟨rfl, fun r hr => ?_⟩
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        simp [openRow]

/-- **The honest shard proof without pinning fits the compact layout of the key**, for the
tensor-batched opening prover of variable arity with pruned multi-proofs. -/
theorem compactFits_honestShardProofUnpinned {key : Key} (hs : key.toSystem = some sys)
    (hrank : rankOk sys = true) (T : FixedTrace Goldilocks) (hT : fixedTraceOk sys T = true)
    (hiff : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    (hw : shardWitnessOk sys w = true) (hpcs : pcsShapeOkU sys 3 w = true)
    (hc : compactWitnessOk sys w = true) (hwire : shardWitnessWireOk w = true)
    (commitIn : List (Merkle.Matrix Goldilocks) → Digest)
    (H1 : MerkleHasher Goldilocks Digest) (H2 : MerkleHasher GoldilocksExt3 Digest)
    (chal : Challenger ChallengerState Goldilocks GoldilocksExt3 Digest)
    (grind : ChallengerState → ℕ → Goldilocks) (P : ShardPolys Fp3Model) (s : ChallengerState)
    (β γ : GoldilocksExt3) :
    CompactFits key.compactShape
      (honestShardProofUnpinned starkModel sys T commitIn chal
        (tensorPcsProve starkModel true (HonestMmcs.pruned H1) (HonestMmcs.pruned H2) chal grind)
        w P s β γ) := by
  unfold honestShardProofUnpinned
  refine compactFits_shardSkeleton hs hw hwire hiff T commitIn P _ _ _ _ _ _ _ _ ?_
  refine compactFriFits_tensorPcsProve hw hpcs hc hiff H1 H2 chal grind _ T P _ _ _ _ _ ?_
  exact claimShape_skeletonU starkModel sys T commitIn hrank hT hiff w P hw _ _ _ _ _ _ _ _

end Proof

end Cryptix.CertiFRI.P3.HonestCompact
