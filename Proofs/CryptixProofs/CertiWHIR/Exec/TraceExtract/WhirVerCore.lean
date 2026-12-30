/-
  Proofs/CryptixProofs/CertiWHIR/Exec/TraceExtract/WhirVerCore.lean
  ------------------------------------------------------------------
  CertiWHIR Boundary 1 — `WhirVerAir` (`Hop 4` / `Hop 4a` / `Hop 4b`) Core Trace Primitives:
  1. `ChronWhirVerAirTrace`: chronological `WhirVerAir` trace structure carrying `DagSatisfied`
     and proving `chron_whirVerAir_sound` + compositional `Hop 4` → `Hop 3` / `Hop 4b` → `Hop 4a`
     → `Hop 3` soundness theorems (100% parametric over `cfg`, `dag`, `hop4aVk?`).
  2. `phaseTableWellFormed`, `whirVerFsmEdge`, `whirVer_fsmExec_flow_sound` (`TAG_FSM_EXEC`),
     and `whirVer_sMem_unique_chain` (`TAG_MEM_INIT`).
  3. Per-row FSM header extraction, zero-assumption `u.st < cfg.phaseTable.size` via
     `dag_flow_zero_ghost_exec`, and full base chip + non-memory `WhirVerChRpc` extraction
     across all 4 FSM chips (`s_FsmMathA`, `s_FsmMathB`, `s_FsmMerkle`, `s_FsmCh`).
-/

import CryptixProofs.CertiWHIR.Exec.TraceExtract.CoreChipExtract
import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushSafe

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.Merkle.Blake2b8Way
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Hop3AirSound
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
open scoped BigOperators

/-! ## 1. Chronological `ChronWhirVerAirTrace` & Soundness (`chron_whirVerAir_sound`) -/

/-- Chronological `WhirVerAir` (`§8`) execution trace bundle for `(pubIo, cfg, dag)`.
Matches `Hop4AirSound.WhirVerAirTrace` on all row/flow/RPC invariants, replaces the unordered
`mem_consistent` hypothesis with exact chronological step-prefix indexing
(`hist.length = u.step ∧ ∀ k, hist[k] ∈ fsmRows ∧ hist[k].1.step = k`), and additionally carries
the extracted straight-line `Ext5` DAG witness `dagSat : DagSatisfied dag dagRegs`! -/
structure ChronWhirVerAirTrace (pubIo : PubIoMap) (cfg : WhirVerConfig) (dag : Array DagEntry) where
  cfgValid  : cfg.isValid = true
  packTable : Nat → UInt64 × UInt64
  b2Table   : Nat → Digest64
  dagRegs   : Nat → GoldilocksExt5
  dagSat    : DagSatisfied dag dagRegs
  fsmRows   : List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks)
  fsm_flow_init :
    edgeNetFlow (fsmRows.map fun e => (e.1, e.2.1)) FsmExecVertex.init = 1
  fsm_flow_halt :
    edgeNetFlow (fsmRows.map fun e => (e.1, e.2.1)) FsmExecVertex.halt = -1
  fsm_flow_mid :
    ∀ x, x ≠ FsmExecVertex.init → x ≠ FsmExecVertex.halt →
      edgeNetFlow (fsmRows.map fun e => (e.1, e.2.1)) x = 0
  fsmRows_valid : ∀ e ∈ fsmRows,
    WhirVerRowHeader cfg e.1 e.2.1 e.2.2 ∧
    WhirVerRowChip pubIo cfg packTable b2Table dagRegs e.1 e.2.1 e.2.2
  mem_consistent : ∀ (hist : List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks))
      (u v : FsmExecVertex) (w : MacroRow Goldilocks),
      (u, v, w) ∈ fsmRows →
      hist.length = u.step →
      (∀ (k : Nat) (hk : k < hist.length), hist[k] ∈ fsmRows ∧ hist[k].1.step = k) →
      let memAt : Nat → GoldilocksExt5 :=
        hist.foldl (fun acc e => whirVerMemStep e.1 e.2.2 acc) (fun _ => GoldilocksExt5.zero)
      (selFsmMathA w = 1 → 1 - w 1 2 = 1 →
        memAt (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩) ∧
      (selFsmMathB w = 1 → w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 →
        let isH := w 2 14 + w 2 15
        memAt (w 1 18 + (isH + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat =
          ⟨isH * w 0 10 + w 2 16 * (w 0 0 + w 2 0) + w 2 17 * w 0 0,
           isH * w 0 11 + w 2 16 * (w 0 1 + w 2 1) + w 2 17 * w 0 1,
           isH * w 0 12 + w 2 16 * (w 0 2 + w 2 2) + w 2 17 * w 0 2,
           isH * w 0 13 + w 2 16 * (w 0 3 + w 2 3) + w 2 17 * w 0 3,
           isH * w 0 14 + w 2 16 * (w 0 4 + w 2 4) + w 2 17 * w 0 4⟩) ∧
      (selFsmMerkle w = 1 → w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 →
        let isR0 := w 2 14 + w 2 15
        memAt (w 1 18 + w 1 19 * w 1 5).toNat =
          ⟨isR0 * w 0 10 + (w 2 17 + w 2 18) * w 0 5,
           isR0 * w 0 11 + (w 2 17 + w 2 18) * w 0 6,
           isR0 * w 0 12 + (w 2 17 + w 2 18) * w 0 7,
           isR0 * w 0 13 + (w 2 17 + w 2 18) * w 0 8,
           isR0 * w 0 14 + (w 2 17 + w 2 18) * w 0 9⟩) ∧
      (selFsmCh w = 1 → fsmChOh w ⟨10, by decide⟩ = 1 →
        memAt (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)

theorem whirVerConfig_isValid_unpack {cfg : WhirVerConfig} (h : cfg.isValid = true) :
    8 ≤ cfg.dagLen ∧ cfg.dagLen % 8 = 0 ∧ cfg.dagLen < fsmHaltSentinel ∧
    1 ≤ cfg.memSize ∧ cfg.memSize ≤ 65536 ∧
    1 ≤ cfg.phaseTable.size ∧ cfg.phaseTable.size ≤ phaseLutSize := by
  unfold WhirVerConfig.isValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private def chronWhirVerPrefix (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) : List (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks) :=
  (List.range i).map fun k =>
    (path.getD k FsmExecVertex.init, path.getD (k + 1) FsmExecVertex.halt, rowAt k)

private def chronWhirVerMemAfter (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) : Nat → GoldilocksExt5 :=
  (chronWhirVerPrefix path rowAt i).foldl (fun acc e => whirVerMemStep e.1 e.2.2 acc)
    (fun _ => GoldilocksExt5.zero)

private theorem chronWhirVerMemAfter_succ (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) (hi : i < path.length) :
    chronWhirVerMemAfter path rowAt (i + 1) =
      whirVerMemStep (path[i]'hi) (rowAt i) (chronWhirVerMemAfter path rowAt i) := by
  have hpre : chronWhirVerPrefix path rowAt (i + 1) =
      chronWhirVerPrefix path rowAt i ++
        [(path.getD i FsmExecVertex.init, path.getD (i + 1) FsmExecVertex.halt, rowAt i)] := by
    unfold chronWhirVerPrefix
    rw [List.range_succ, List.map_append, List.map_singleton]
  unfold chronWhirVerMemAfter
  rw [hpre, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem path FsmExecVertex.init hi]

private def chronWhirVerTape {pubIo : PubIoMap} {cfg : WhirVerConfig} {dag : Array DagEntry}
    (T : ChronWhirVerAirTrace pubIo cfg dag) (rowAt : Nat → MacroRow Goldilocks) : FsmTape :=
  { witScalar := fun s =>
      if selFsmMerkle (rowAt s) == 1 then (rowAt s) 2 19
      else if selFsmCh (rowAt s) == 1 && fsmChOh (rowAt s) ⟨10, by decide⟩ == 1 then
        (rowAt s) 0 5 + fieldOfNat 256 * (rowAt s) 0 6
      else (rowAt s) 1 12
    witSib    := fun s k => (rowAt s) 0 ⟨k.val, by omega⟩
    packTable := T.packTable
    b2Table   := T.b2Table
    dagRegs   := T.dagRegs
    invWit    := fun s => ⟨(rowAt s) 0 0, (rowAt s) 0 1, (rowAt s) 0 2, (rowAt s) 0 3, (rowAt s) 0 4⟩ }

private theorem chron_whirVer_run_from {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {path : List FsmExecVertex} {memAt : Nat → Nat → GoldilocksExt5}
    (hst_ok : ∀ (i : Nat) (hi : i + 1 < path.length), path[i].st < table.size)
    (hpathLast : ∀ (hi : path.length - 1 < path.length),
      path[path.length - 1]'hi = FsmExecVertex.halt)
    (hstep_sim : ∀ (i : Nat) (hi : i + 1 < path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      let u := path[i]
      let sCur : FsmState :=
        { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
          e := u.e, y := u.y, mem := memAt i }
      fsmStep pubIo memSize tape table[u.st]! sCur = some (Sum.inl true) ∨
      (path[i + 1].step = i + 1 ∧
       fsmStep pubIo memSize tape table[u.st]! sCur = some (Sum.inr
         { step := path[i + 1].step, st := path[i + 1].st,
           idx := path[i + 1].idx, j := path[i + 1].j, a0 := path[i + 1].a0, a1 := path[i + 1].a1,
           e := path[i + 1].e, y := path[i + 1].y, mem := memAt (i + 1) }))) :
    ∀ (rem i : Nat) (hi : i + 2 + rem = path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      runWhirVerFsmFuel table pubIo memSize tape (rem + 1)
        { step := (path[i]'(by omega)).step, st := (path[i]'(by omega)).st,
          idx := (path[i]'(by omega)).idx, j := (path[i]'(by omega)).j,
          a0 := (path[i]'(by omega)).a0, a1 := (path[i]'(by omega)).a1,
          e := (path[i]'(by omega)).e, y := (path[i]'(by omega)).y, mem := memAt i } = some true := by
  intro rem; induction rem with
  | zero =>
    intro i hi hsteps
    have hst_lt : (path[i]'(by omega)).st < table.size := hst_ok i (by omega)
    have hget : table[(path[i]'(by omega)).st]? = some (table[(path[i]'(by omega)).st]!) := by
      rw [Array.getElem?_eq_getElem hst_lt, getElem!_pos]
    rcases hstep_sim i (by omega) hsteps with hhalt | ⟨hst_nxt, _⟩
    · unfold runWhirVerFsmFuel; rw [hget]; dsimp only; rw [hhalt]
    · exfalso
      have hl : (path[i + 1]'(by omega)).step = 0 := by
        have h1 : path[i + 1]'(by omega) = path[path.length - 1]'(by omega) := by congr 1; omega
        rw [h1, hpathLast (by omega)]; rfl
      omega
  | succ rem ih =>
    intro i hi hsteps
    have hst_lt : (path[i]'(by omega)).st < table.size := hst_ok i (by omega)
    have hget : table[(path[i]'(by omega)).st]? = some (table[(path[i]'(by omega)).st]!) := by
      rw [Array.getElem?_eq_getElem hst_lt, getElem!_pos]
    rcases hstep_sim i (by omega) hsteps with hhalt | ⟨hst_nxt, hnext⟩
    · unfold runWhirVerFsmFuel; rw [hget]; dsimp only; rw [hhalt]
    · unfold runWhirVerFsmFuel; rw [hget]; dsimp only; rw [hnext]; dsimp only
      exact ih (i + 1) (by omega) fun k hk =>
        if hki : k ≤ i then hsteps k hki else by
          have : k = i + 1 := by omega
          subst this; exact hst_nxt

private theorem hdr_ue_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) :
    u.e = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ := by
  have h0 := hdr.hwe0; have h1 := hdr.hwe1; have h2 := hdr.hwe2; have h3 := hdr.hwe3; have h4 := hdr.hwe4
  cases he : u.e; simp [he] at h0 h1 h2 h3 h4; rw [h0, h1, h2, h3, h4]

private theorem hdr_uy_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) :
    u.y = ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
  have h0 := hdr.hwy0; have h1 := hdr.hwy1; have h2 := hdr.hwy2; have h3 := hdr.hwy3; have h4 := hdr.hwy4
  cases hy : u.y; simp [hy] at h0 h1 h2 h3 h4; rw [h0, h1, h2, h3, h4]

private theorem hdr_entry_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) :
    cfg.phaseTable[u.st]! =
      { op := cfg.phaseTable[u.st]!.op, p0 := w 1 18, p1 := w 1 19, p2 := w 3 0, nxt := cfg.phaseTable[u.st]!.nxt } := by
  have hp0 := hdr.hwP0; have hp1 := hdr.hwP1; have hp2 := hdr.hwP2
  cases he : cfg.phaseTable[u.st]!; simp [he] at hp0 hp1 hp2 ⊢; exact ⟨hp0.symm, hp1.symm, hp2.symm⟩

private theorem hdr_sCur_eq {cfg : WhirVerConfig} {u v : FsmExecVertex}
    {w : MacroRow Goldilocks} (hdr : WhirVerRowHeader cfg u v w) (memCur : Nat → GoldilocksExt5) :
    ({ step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
       e := u.e, y := u.y, mem := memCur } : FsmState) =
    { step := u.step, st := u.st, idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
      e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩, mem := memCur } := by
  rw [hdr.hwIdx, hdr.hwJ, hdr.hwA0, hdr.hwA1, hdr_ue_eq hdr, hdr_uy_eq hdr]

private theorem chronWhirVerPrefix_getElem (path : List FsmExecVertex)
    (rowAt : Nat → MacroRow Goldilocks) (i k : Nat)
    (hk : k < (chronWhirVerPrefix path rowAt i).length) (hk1 : k + 1 < path.length) :
    (chronWhirVerPrefix path rowAt i)[k]'hk = (path[k]'(by omega), path[k + 1]'hk1, rowAt k) := by
  have hki : k < i := by unfold chronWhirVerPrefix at hk; simp at hk; exact hk
  change ((List.range i).map fun k =>
    (path.getD k FsmExecVertex.init, path.getD (k + 1) FsmExecVertex.halt, rowAt k))[k]'(by simpa using hki) = _
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem path FsmExecVertex.init (by omega : k < path.length),
      List.getD_eq_getElem path FsmExecVertex.halt hk1]

private theorem chron_step_mathA {pubIo : PubIoMap} {cfg : WhirVerConfig}
    {u v : FsmExecVertex} {w : MacroRow Goldilocks} {memCur : Nat → GoldilocksExt5}
    {tape : FsmTape} {i : Nat}
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsMa : selFsmMathA w = 1) (hsMk0 : selFsmMerkle w = 0) (hsCh0 : selFsmCh w = 0)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hMaR : ∀ r ∈ fsmMathAResiduals w, r = Goldilocks.zero)
    (hMaAddr : (1 : Goldilocks) - w 1 2 = 1 → (w 1 18 + w 1 19 * w 1 5).toNat < cfg.memSize)
    (hMaMem : (1 : Goldilocks) - w 1 2 = 1 →
      memCur (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (hve : v.e = if cfg.phaseTable[u.st]!.op = 1 ∨ cfg.phaseTable[u.st]!.op = 3 ∨
        cfg.phaseTable[u.st]!.op = 5 ∨ cfg.phaseTable[u.st]!.op = 6 then u.e
      else ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩)
    (hvy : v.y = if cfg.phaseTable[u.st]!.op = 1 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else u.y) :
    v.step = i + 1 ∧
    fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } =
      some (Sum.inr
        { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
          e := v.e, y := v.y, mem := whirVerMemStep u w memCur }) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord39 : 39 < Goldilocks.order := by unfold Goldilocks.order; decide
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (by decide)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  obtain ⟨op, hop7, hwOp', sN, hstep, hsN_step, hsN_st, hstepN, hstN, hidxN, hjN, ha0N, ha1N,
    heN, hyN, hwr25, hne25⟩ :=
    fsmMathA_row_sound w hsMa hFma hMaR u.step u.st cfg.phaseTable[u.st]!.nxt
      hdr.hstep_lt hdr.hwStep hdr.hwSt hdr.hwNxt pubIo cfg.memSize memCur
      (fun hEn => ⟨hMaAddr hEn, hMaMem hEn⟩) tape
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (lt_trans hdr.hop_lt hord39) (by omega) (hdr.hwOp.symm.trans hwOp')
  have hvstep : v.step = i + 1 := by
    have h1 := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; unfold Goldilocks.order; omega) (hdr.hwStepN.symm.trans hstepN)
    omega
  have hvst : v.st = cfg.phaseTable[u.st]!.nxt :=
    gl_ofNat_inj_of_lt hdr.hvSt_lt (lt_trans hdr.hnxt_lt hord) (hdr.hwStN.symm.trans hstN)
  have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
    by_cases h25 : op = 2 ∨ op = 5
    · obtain ⟨hoh25, hsm⟩ := hwr25 h25
      rw [hsm]; funext a; unfold whirVerMemStep
      rw [hsMa, hoh25, h1eq1, Bool.true_and, Bool.true_and]
      by_cases ha : a = (w 1 18 + w 1 19 * w 1 5).toNat
      · simp only [beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm, ↓reduceIte]
      · simp only [beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), Bool.false_eq_true, ↓reduceIte,
          hsMk0, hsCh0, h0ne1, Bool.false_and]
    · obtain ⟨hoh25, hsm⟩ := hne25 ⟨fun h => h25 (Or.inl h), fun h => h25 (Or.inr h)⟩
      rw [hsm]; funext a; unfold whirVerMemStep
      rw [hsMa, hoh25, hsMk0, hsCh0]
      simp only [h1eq1, h0ne1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvstep, ?_⟩
  rw [hdr_entry_eq hdr, hop_eq, hdr_sCur_eq hdr memCur, hstep]; congr 2; cases sN
  dsimp only at hsN_step hsN_st hidxN hjN ha0N ha1N heN hyN hmem_eq
  rw [FsmState.mk.injEq]
  refine ⟨by omega, hsN_st.trans hvst.symm, hidxN.symm.trans hdr.hwIdxN,
    hjN.symm.trans hdr.hwJN, ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N,
    by rw [heN, hve, hop_eq, hdr_ue_eq hdr], by rw [hyN, hvy, hop_eq, hdr_uy_eq hdr], hmem_eq⟩

private theorem chron_step_mathB {pubIo : PubIoMap} {cfg : WhirVerConfig}
    {u v : FsmExecVertex} {w : MacroRow Goldilocks} {memCur : Nat → GoldilocksExt5}
    {tape : FsmTape} {i : Nat}
    (htblLe : cfg.phaseTable.size ≤ phaseLutSize)
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsMb : selFsmMathB w = 1) (hsMa0 : selFsmMathA w = 0) (hsMk0 : selFsmMerkle w = 0) (hsCh0 : selFsmCh w = 0)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hMbR : ∀ r ∈ fsmMathBResiduals w, r = Goldilocks.zero)
    (hMbAddr : w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 →
      (w 1 18 + (w 2 14 + w 2 15 + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat < cfg.memSize)
    (hMbMem : w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 →
      let isH := w 2 14 + w 2 15
      memCur (w 1 18 + (isH + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat =
        ⟨isH * w 0 10 + w 2 16 * (w 0 0 + w 2 0) + w 2 17 * w 0 0,
         isH * w 0 11 + w 2 16 * (w 0 1 + w 2 1) + w 2 17 * w 0 1,
         isH * w 0 12 + w 2 16 * (w 0 2 + w 2 2) + w 2 17 * w 0 2,
         isH * w 0 13 + w 2 16 * (w 0 3 + w 2 3) + w 2 17 * w 0 3,
         isH * w 0 14 + w 2 16 * (w 0 4 + w 2 4) + w 2 17 * w 0 4⟩)
    (hve : v.e = if cfg.phaseTable[u.st]!.op = 10 ∨ cfg.phaseTable[u.st]!.op = 11 then u.e
      else ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩)
    (hvy : v.y = if cfg.phaseTable[u.st]!.op = 10 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ else u.y) :
    v.step = i + 1 ∧
    fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } =
      some (Sum.inr
        { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
          e := v.e, y := v.y, mem := whirVerMemStep u w memCur }) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord39 : 39 < Goldilocks.order := by unfold Goldilocks.order; decide
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (by decide)
  have hstOrd : u.st < Goldilocks.order := by
    have h1 := hdr.hst_lt; unfold phaseLutSize Goldilocks.order at *; omega
  obtain ⟨op, hop7, hop12, hwOp', sN, hstep, hsN_step, hsN_st_lt, hstepN, hstN, hidxN, hjN, ha0N, ha1N,
    heN, hyN, hmem_s⟩ :=
    fsmMathB_row_sound w hsMb hFma hMbR u.step u.st cfg.phaseTable[u.st]!.nxt
      hdr.hstep_lt hstOrd (lt_trans hdr.hnxt_lt hord) hdr.hwStep hdr.hwSt hdr.hwNxt pubIo cfg.memSize
      memCur (fun hEn => ⟨hMbAddr hEn, hMbMem hEn⟩) tape
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (lt_trans hdr.hop_lt hord39) (by omega) (hdr.hwOp.symm.trans hwOp')
  have hvstep : v.step = i + 1 := by
    have h1 := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; unfold Goldilocks.order; omega) (hdr.hwStepN.symm.trans hstepN)
    omega
  have hvst : v.st = sN.st := gl_ofNat_inj_of_lt hdr.hvSt_lt hsN_st_lt (hdr.hwStN.symm.trans hstN)
  have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
    rw [hmem_s]; funext a; unfold whirVerMemStep
    rw [hsMa0, hsMk0, hsCh0]; simp only [h0ne1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvstep, ?_⟩
  rw [hdr_entry_eq hdr, hop_eq, hdr_sCur_eq hdr memCur, hstep]; congr 2; cases sN
  dsimp only at hsN_step hvst hidxN hjN ha0N ha1N heN hyN hmem_eq
  rw [FsmState.mk.injEq]
  refine ⟨by omega, hvst.symm, hidxN.symm.trans hdr.hwIdxN, hjN.symm.trans hdr.hwJN,
    ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N,
    by rw [heN, hve, hop_eq, hdr_ue_eq hdr], by rw [hyN, hvy, hop_eq, hdr_uy_eq hdr], hmem_eq⟩

private theorem chron_step_merkle {pubIo : PubIoMap} {cfg : WhirVerConfig}
    {u v : FsmExecVertex} {w : MacroRow Goldilocks} {memCur : Nat → GoldilocksExt5}
    {tape : FsmTape} {i : Nat}
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsMk : selFsmMerkle w = 1) (hsMa0 : selFsmMathA w = 0) (hsCh0 : selFsmCh w = 0)
    (hFma : ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
      (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩)
      (fun k => w 0 ⟨10 + k.val, by omega⟩) (fun k => w 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero)
    (hMkR : ∀ r ∈ fsmMerkleResiduals w, r = Goldilocks.zero)
    (hMkAddr : w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 → (w 1 18 + w 1 19 * w 1 5).toNat < cfg.memSize)
    (hMkMem : w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 →
      let isR0 := w 2 14 + w 2 15
      memCur (w 1 18 + w 1 19 * w 1 5).toNat =
        ⟨isR0 * w 0 10 + (w 2 17 + w 2 18) * w 0 5,
         isR0 * w 0 11 + (w 2 17 + w 2 18) * w 0 6,
         isR0 * w 0 12 + (w 2 17 + w 2 18) * w 0 7,
         isR0 * w 0 13 + (w 2 17 + w 2 18) * w 0 8,
         isR0 * w 0 14 + (w 2 17 + w 2 18) * w 0 9⟩)
    (hTapeWit : tape.witScalar u.step = w 2 19)
    (hTapeInv : tape.invWit u.step = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hMkPack : w 2 15 = 1 → tape.packTable (w 2 0).toNat = ((w 1 6).toNat.toUInt64, (w 2 19).toNat.toUInt64))
    (hve_y : cfg.phaseTable[u.st]!.op ≠ 17 →
      v.e = (if cfg.phaseTable[u.st]!.op = 13 then ⟨w 2 0 + 1, w 2 1, w 2 2, w 2 3, w 2 4⟩
             else if cfg.phaseTable[u.st]!.op = 15 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
             else if cfg.phaseTable[u.st]!.op = 16 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
             else u.e) ∧ v.y = u.y) :
    (v.st = fsmHaltSentinel ∧ cfg.phaseTable[u.st]!.op = opFsmHaltAccept ∧
     fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } = some (Sum.inl true)) ∨
    (v.step = i + 1 ∧
     fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
       { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
         e := u.e, y := u.y, mem := memCur } =
       some (Sum.inr
         { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
           e := v.e, y := v.y, mem := whirVerMemStep u w memCur })) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord39 : 39 < Goldilocks.order := by unfold Goldilocks.order; decide
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (by decide)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  obtain ⟨op, hop12, hop19, hwOp', hmkCase⟩ :=
    fsmMerkle_row_sound w hsMk hFma hMkR u.step u.st cfg.phaseTable[u.st]!.nxt
      hdr.hstep_lt (lt_trans hdr.hnxt_lt hord) hdr.hwStep hdr.hwSt hdr.hwNxt pubIo cfg.memSize
      memCur (fun hEn => ⟨hMkAddr hEn, hMkMem hEn⟩) tape hTapeWit hTapeInv hMkPack
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (lt_trans hdr.hop_lt hord39) (by omega) (hdr.hwOp.symm.trans hwOp')
  rcases hmkCase with ⟨rfl, _, _, hw18, _, _, _, _, hhalt⟩ |
                      ⟨hop_ne17, sN, hstep, hsN_step, hsN_st_lt, hstepN, hstN, hidxN, hjN, ha0N, ha1N,
                       heN, hyN, hwrR0, hneR0⟩
  · left
    refine ⟨gl_ofNat_inj_of_lt hdr.hvSt_lt hord (hdr.hwStN.symm.trans hw18), hop_eq, ?_⟩
    rw [hdr_entry_eq hdr, hop_eq, hdr_sCur_eq hdr memCur]; exact hhalt
  · right
    have hvstep : v.step = i + 1 := by
      have h1 := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; unfold Goldilocks.order; omega) (hdr.hwStepN.symm.trans hstepN)
      omega
    have hvst : v.st = sN.st := gl_ofNat_inj_of_lt hdr.hvSt_lt hsN_st_lt (hdr.hwStN.symm.trans hstN)
    have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
      by_cases hr0 : op = 12 ∨ op = 13
      · obtain ⟨hr1, hsm⟩ := hwrR0 hr0
        rw [hsm]; funext a; unfold whirVerMemStep; rw [hsMa0, hsMk, hr1]
        by_cases ha : a = (w 1 18 + w 1 19 * w 1 5).toNat
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm]
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), hsCh0]
      · obtain ⟨hr0', hsm⟩ := hneR0 ⟨fun h => hr0 (Or.inl h), fun h => hr0 (Or.inr h)⟩
        rw [hsm]; funext a; unfold whirVerMemStep; rw [hsMa0, hsMk, hr0', hsCh0]
        simp only [h1eq1, h0ne1, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have ⟨hve, hvy⟩ := hve_y (by rw [hop_eq]; exact hop_ne17)
    refine ⟨hvstep, ?_⟩
    rw [hdr_entry_eq hdr, hop_eq, hdr_sCur_eq hdr memCur, hstep]; congr 2; cases sN
    dsimp only at hsN_step hvst hidxN hjN ha0N ha1N heN hyN hmem_eq
    rw [FsmState.mk.injEq]
    refine ⟨by omega, hvst.symm, hidxN.symm.trans hdr.hwIdxN, hjN.symm.trans hdr.hwJN,
      ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N,
      by rw [heN, hve, hop_eq, hdr_ue_eq hdr], by rw [hyN, hvy, hdr_uy_eq hdr], hmem_eq⟩

private theorem chron_step_ch {pubIo : PubIoMap} {cfg : WhirVerConfig}
    {u v : FsmExecVertex} {w : MacroRow Goldilocks} {memCur : Nat → GoldilocksExt5}
    {tape : FsmTape} {i : Nat}
    (hdr : WhirVerRowHeader cfg u v w) (hi_step : u.step = i)
    (hsCh : selFsmCh w = 1) (hsMa0 : selFsmMathA w = 0) (hsMk0 : selFsmMerkle w = 0)
    (hChR : ∀ r ∈ fsmChResiduals w, r = Goldilocks.zero)
    (hChMem : fsmChOh w ⟨10, by decide⟩ = 1 →
      memCur (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hTapeWit : (fsmChOh w ⟨10, by decide⟩ = 1 → tape.witScalar u.step = w 0 5 + fieldOfNat 256 * w 0 6) ∧
      (fsmChOh w ⟨10, by decide⟩ = 0 → tape.witScalar u.step = w 1 12))
    (hTapeSib : ∀ k : Fin 8, tape.witSib u.step k = w 0 ⟨k.val, by omega⟩)
    (hRpc : WhirVerChRpc pubIo cfg.memSize tape.packTable tape.b2Table tape.dagRegs w)
    (hve : v.e =
      if cfg.phaseTable[u.st]!.op = 19 ∨ cfg.phaseTable[u.st]!.op = 22 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, 0⟩
      else if cfg.phaseTable[u.st]!.op = 26 then ⟨1, w 2 5, w 2 2, w 2 3, 0⟩
      else if cfg.phaseTable[u.st]!.op = 28 then ⟨1, w 2 5, w 2 1, (w 2 2 - w 1 19) * inv2Base, 0⟩
      else if cfg.phaseTable[u.st]!.op = 29 then ⟨w 0 1, w 0 2 + 1, w 0 3, w 0 4, 0⟩
      else if cfg.phaseTable[u.st]!.op = 31 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
      else if cfg.phaseTable[u.st]!.op = 32 then ⟨w 2 1, w 2 2, w 2 3, w 2 4, w 1 5⟩
      else if cfg.phaseTable[u.st]!.op = 37 then ⟨w 1 5, 0, 0, 0, 0⟩
      else u.e)
    (hvy : v.y = if cfg.phaseTable[u.st]!.op = 26 ∨ cfg.phaseTable[u.st]!.op = 28 then
        ⟨w 2 5 + Goldilocks.ofNat 26, w 2 6, w 2 7, w 2 8, w 2 9⟩ else u.y) :
    v.step = i + 1 ∧
    fsmStep pubIo cfg.memSize tape cfg.phaseTable[u.st]!
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := memCur } =
      some (Sum.inr
        { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
          e := v.e, y := v.y, mem := whirVerMemStep u w memCur }) := by
  have hord : fsmHaltSentinel < Goldilocks.order := by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega
  have hord39 : 39 < Goldilocks.order := by unfold Goldilocks.order; decide
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (by decide)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  obtain ⟨op, hop19, hop39, hwOp', sN, hstep, hsN_step, hsN_st, hstepN, hstN, hidxN, hjN,
    ha0N, ha1N, heN, hyN, hwr21, hwr29, hne2129⟩ :=
    fsmCh_row_sound w hsCh hChR u.step u.st cfg.phaseTable[u.st]!.nxt
      hdr.hstep_lt hdr.hwStep hdr.hwSt hdr.hwNxt pubIo cfg.memSize memCur tape hTapeWit hTapeSib
      ⟨hRpc.rpc0, hRpc.rpc1, hRpc.rpc2, hRpc.rpc3, hRpc.rpc4, hRpc.rpc5, hRpc.rpc6, hRpc.rpc7,
       hRpc.rpc8, hRpc.rpc9,
       fun h10 => let ⟨a, b, c⟩ := hRpc.rpc10 h10; ⟨a, b, c, hChMem h10⟩,
       hRpc.rpc11, hRpc.rpc12⟩
  have hop_eq : cfg.phaseTable[u.st]!.op = op :=
    gl_ofNat_inj_of_lt (lt_trans hdr.hop_lt hord39) (by omega) (hdr.hwOp.symm.trans hwOp')
  have hvstep : v.step = i + 1 := by
    have h1 := gl_ofNat_inj_of_lt hdr.hvStep_lt (by have := hdr.hstep_lt; unfold Goldilocks.order; omega) (hdr.hwStepN.symm.trans hstepN)
    omega
  have hvst : v.st = cfg.phaseTable[u.st]!.nxt :=
    gl_ofNat_inj_of_lt hdr.hvSt_lt (lt_trans hdr.hnxt_lt hord) (hdr.hwStN.symm.trans hstN)
  have hmem_eq : sN.mem = whirVerMemStep u w memCur := by
    by_cases h21 : op = 21
    · obtain ⟨hoh2, hoh10, hsm⟩ := hwr21 h21
      rw [hsm]; funext a; unfold whirVerMemStep; rw [hsMa0, hsMk0, hsCh, hoh2, hoh10]
      by_cases ha : a = (w 1 18).toNat
      · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm]
      · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), Bool.and_false]
    · by_cases h29 : op = 29
      · obtain ⟨hoh2, hoh10, hsm⟩ := hwr29 h29
        rw [hsm]; funext a; unfold whirVerMemStep; rw [hsMa0, hsMk0, hsCh, hoh2, hoh10]
        by_cases ha : a = (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm, Bool.and_false]
        · simp only [h0ne1, h1eq1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha), Bool.and_false]
      · obtain ⟨hoh2, hoh10, hsm⟩ := hne2129 ⟨h21, h29⟩
        rw [hsm]; funext a; unfold whirVerMemStep; rw [hsMa0, hsMk0, hsCh, hoh2, hoh10]
        simp only [h1eq1, h0ne1, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvstep, ?_⟩
  rw [hdr_entry_eq hdr, hop_eq, hdr_sCur_eq hdr memCur, hstep]; congr 2; cases sN
  dsimp only at hsN_step hsN_st hidxN hjN ha0N ha1N heN hyN hmem_eq
  rw [FsmState.mk.injEq]
  refine ⟨by omega, hsN_st.trans hvst.symm, hidxN.symm.trans hdr.hwIdxN,
    hjN.symm.trans hdr.hwJN, ha0N.symm.trans hdr.hwA0N, ha1N.symm.trans hdr.hwA1N,
    by rw [heN, hve, hop_eq, hdr_ue_eq hdr]; rfl, by rw [hyN, hvy, hop_eq, hdr_uy_eq hdr]; rfl, hmem_eq⟩

private theorem chronWhirVerTape_witMk {pubIo : PubIoMap} {cfg : WhirVerConfig} {dag : Array DagEntry}
    (T : ChronWhirVerAirTrace pubIo cfg dag) (rowAt : Nat → MacroRow Goldilocks) (s : Nat)
    (hsMk : selFsmMerkle (rowAt s) = 1) :
    (chronWhirVerTape T rowAt).witScalar s = (rowAt s) 2 19 := by
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  unfold chronWhirVerTape; dsimp only; simp only [hsMk, h1eq1, ↓reduceIte]

private theorem chronWhirVerTape_witCh1 {pubIo : PubIoMap} {cfg : WhirVerConfig} {dag : Array DagEntry}
    (T : ChronWhirVerAirTrace pubIo cfg dag) (rowAt : Nat → MacroRow Goldilocks) (s : Nat)
    (hsMk0 : selFsmMerkle (rowAt s) = 0) (hsCh : selFsmCh (rowAt s) = 1)
    (h10 : fsmChOh (rowAt s) ⟨10, by decide⟩ = 1) :
    (chronWhirVerTape T rowAt).witScalar s = (rowAt s) 0 5 + fieldOfNat 256 * (rowAt s) 0 6 := by
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (by decide)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  unfold chronWhirVerTape; dsimp only
  simp only [hsMk0, hsCh, h10, h0ne1, h1eq1, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

private theorem chronWhirVerTape_witCh0 {pubIo : PubIoMap} {cfg : WhirVerConfig} {dag : Array DagEntry}
    (T : ChronWhirVerAirTrace pubIo cfg dag) (rowAt : Nat → MacroRow Goldilocks) (s : Nat)
    (hsMk0 : selFsmMerkle (rowAt s) = 0) (hsCh : selFsmCh (rowAt s) = 1)
    (h10 : fsmChOh (rowAt s) ⟨10, by decide⟩ = 0) :
    (chronWhirVerTape T rowAt).witScalar s = (rowAt s) 1 12 := by
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (by decide)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  unfold chronWhirVerTape; dsimp only
  simp only [hsMk0, hsCh, h10, h0ne1, h1eq1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem chron_whirVer_step_sim {pubIo : PubIoMap} {cfg : WhirVerConfig} {dag : Array DagEntry}
    (T : ChronWhirVerAirTrace pubIo cfg dag) (htblLe : cfg.phaseTable.size ≤ phaseLutSize)
    (path : List FsmExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (hrowAt_mem : ∀ (i : Nat) (hi : i + 1 < path.length),
      (path[i], path[i + 1], rowAt i) ∈ T.fsmRows)
    (i : Nat) (hi : i + 1 < path.length)
    (hsteps : ∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) :
    let u := path[i]
    let sCur : FsmState :=
      { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
        e := u.e, y := u.y, mem := chronWhirVerMemAfter path rowAt i }
    fsmStep pubIo cfg.memSize (chronWhirVerTape T rowAt) cfg.phaseTable[u.st]! sCur = some (Sum.inl true) ∨
    (path[i + 1].step = i + 1 ∧
     fsmStep pubIo cfg.memSize (chronWhirVerTape T rowAt) cfg.phaseTable[u.st]! sCur = some (Sum.inr
       { step := path[i + 1].step, st := path[i + 1].st,
         idx := path[i + 1].idx, j := path[i + 1].j, a0 := path[i + 1].a0, a1 := path[i + 1].a1,
         e := path[i + 1].e, y := path[i + 1].y, mem := chronWhirVerMemAfter path rowAt (i + 1) })) := by
  have hmem_i := hrowAt_mem i hi
  obtain ⟨hdr, hchip⟩ := T.fsmRows_valid (path[i], path[i + 1], rowAt i) hmem_i
  have hi_step : path[i].step = i := hsteps i (le_refl i)
  have hmc := T.mem_consistent (chronWhirVerPrefix path rowAt i) path[i] path[i + 1] (rowAt i) hmem_i
    (by unfold chronWhirVerPrefix; rw [List.length_map, List.length_range, hi_step])
    (fun k hk => by
      have hki : k < i := by unfold chronWhirVerPrefix at hk; simp at hk; exact hk
      rw [chronWhirVerPrefix_getElem path rowAt i k hk (by omega)]
      exact ⟨hrowAt_mem k (by omega), hsteps k (by omega)⟩)
  dsimp only
  rw [chronWhirVerMemAfter_succ path rowAt i (by omega)]
  cases hchip with
  | mathA hsMa hsMk0 hsCh0 hFma hMaR hMaAddr hve hvy =>
    exact Or.inr (chron_step_mathA hdr hi_step hsMa hsMk0 hsCh0 hFma hMaR hMaAddr (hmc.1 hsMa) hve hvy)
  | mathB hsMb hsMa0 hsMk0 hsCh0 hFma hMbR hMbAddr hve hvy =>
    exact Or.inr (chron_step_mathB htblLe hdr hi_step hsMb hsMa0 hsMk0 hsCh0 hFma hMbR hMbAddr (hmc.2.1 hsMb) hve hvy)
  | merkle hsMk hsMa0 hsCh0 hFma hMkR hMkAddr hMkPack hve_y =>
    exact (chron_step_merkle hdr hi_step hsMk hsMa0 hsCh0 hFma hMkR hMkAddr (hmc.2.2.1 hsMk)
      (by rw [hi_step]; exact chronWhirVerTape_witMk T rowAt i hsMk)
      (by dsimp only [chronWhirVerTape]; rw [hi_step])
      hMkPack hve_y).imp (fun h => h.2.2) id
  | ch hsCh hsMa0 hsMk0 hChR hve hvy hRpc =>
    exact Or.inr (chron_step_ch hdr hi_step hsCh hsMa0 hsMk0 hChR (hmc.2.2.2 hsCh)
      ⟨fun h10 => by rw [hi_step]; exact chronWhirVerTape_witCh1 T rowAt i hsMk0 hsCh h10,
       fun h10 => by rw [hi_step]; exact chronWhirVerTape_witCh0 T rowAt i hsMk0 hsCh h10⟩
      (fun _ => by dsimp only [chronWhirVerTape]; rw [hi_step])
      hRpc hve hvy)

/-- **Chronological `WhirVerAir` Soundness Theorem (`chron_whirVerAir_sound`):**
From ANY `ChronWhirVerAirTrace pubIo cfg dag`, constructs a concrete witness `tape : FsmTape`
and finite step count `steps` such that BOTH `DagSatisfied dag tape.dagRegs` AND
`runWhirVerFsm cfg.phaseTable pubIo cfg.memSize (steps + 1) tape = some true`! -/
theorem chron_whirVerAir_sound {pubIo : PubIoMap} {cfg : WhirVerConfig} {dag : Array DagEntry}
    (T : ChronWhirVerAirTrace pubIo cfg dag) :
    ∃ (tape : FsmTape) (steps : Nat),
      DagSatisfied dag tape.dagRegs ∧
      runWhirVerFsm cfg.phaseTable pubIo cfg.memSize (steps + 1) tape = some true := by
  have htblLe : cfg.phaseTable.size ≤ phaseLutSize := (whirVerConfig_isValid_unpack T.cfgValid).2.2.2.2.2.2
  let edges := T.fsmRows.map fun e => (e.1, e.2.1)
  have hnosink : ∀ e ∈ edges, e.1 ≠ FsmExecVertex.halt := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hmem, rfl⟩
    have hst : u.st < cfg.phaseTable.size := (T.fsmRows_valid _ hmem).1.hst_lt
    intro heq
    have hst_eq : u.st = fsmHaltSentinel := congrArg FsmExecVertex.st heq
    unfold fsmHaltSentinel pcHaltSentinel phaseLutSize at *; omega
  have hne : FsmExecVertex.init ≠ FsmExecVertex.halt := by
    intro h; have := congrArg FsmExecVertex.st h
    dsimp [FsmExecVertex.init, FsmExecVertex.halt, fsmHaltSentinel, pcHaltSentinel] at this; omega
  obtain ⟨path, hhead, hlast, hpath⟩ :=
    dag_flow_extract_path edges.length edges FsmExecVertex.init FsmExecVertex.halt
      (le_refl _) hne hnosink T.fsm_flow_init T.fsm_flow_halt T.fsm_flow_mid
  classical
  have hrow_ex : ∀ (i : Nat) (hi : i + 1 < path.length),
      ∃ w : MacroRow Goldilocks, (path[i], path[i + 1], w) ∈ T.fsmRows := by
    intro i hi
    rcases List.mem_map.mp (hpath i hi) with ⟨⟨u, v, w⟩, hmem, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨w, hmem⟩
  let rowAt (i : Nat) : MacroRow Goldilocks :=
    if hi : i + 1 < path.length then Classical.choose (hrow_ex i hi) else fun _ _ => 0
  have hrowAt_mem : ∀ (i : Nat) (hi : i + 1 < path.length),
      (path[i], path[i + 1], rowAt i) ∈ T.fsmRows := fun i hi => by
    simp only [rowAt, hi, ↓reduceDIte]; exact Classical.choose_spec (hrow_ex i hi)
  have hlen_ge2 : 2 ≤ path.length := by
    cases path with
    | nil => simp at hhead
    | cons p0 ps =>
      cases ps with
      | nil => exact absurd ((Option.some.inj hhead).symm.trans (Option.some.inj hlast)) hne
      | cons _ _ => simp
  have hpath0 : path[0]'(by omega) = FsmExecVertex.init := by
    cases path with
    | nil => simp at hhead
    | cons p0 ps => exact Option.some.inj hhead
  have hpathLast : ∀ (hi : path.length - 1 < path.length),
      path[path.length - 1]'hi = FsmExecVertex.halt := fun hi => by
    have h1 : path.getLast? = some (path[path.length - 1]'hi) := by
      rw [List.getLast?_eq_getElem?]; simp [List.getElem?_eq_getElem hi]
    exact Option.some.inj (h1.symm.trans hlast)
  refine ⟨chronWhirVerTape T rowAt, path.length - 2, T.dagSat, ?_⟩
  unfold runWhirVerFsm
  have h0 := chron_whirVer_run_from (fun i hi => (T.fsmRows_valid _ (hrowAt_mem i hi)).1.hst_lt)
    hpathLast (chron_whirVer_step_sim T htblLe path rowAt hrowAt_mem) (path.length - 2) 0 (by omega)
    (fun k hk => by have hk0 : k = 0 := by omega
                    subst hk0; rw [hpath0]; rfl)
  have hst0 :
      ({ step := (path[0]'(by omega)).step, st := (path[0]'(by omega)).st,
         idx := (path[0]'(by omega)).idx, j := (path[0]'(by omega)).j,
         a0 := (path[0]'(by omega)).a0, a1 := (path[0]'(by omega)).a1,
         e := (path[0]'(by omega)).e, y := (path[0]'(by omega)).y,
         mem := chronWhirVerMemAfter path rowAt 0 } : FsmState) = FsmState.init := by
    rw [hpath0]; rfl
  rw [hst0] at h0
  exact h0

/-- **Compositional Chronological `Hop 4` → `Hop 3` Bound Soundness:**
Composes `chron_whirVerAir_sound` (including `DagSatisfied dag tape.dagRegs`!) with guest schedule
refinement `hScheduleSound` to yield an accepted `Hop 3` `F9 04` envelope plus unpacked WHIR check. -/
theorem chron_hop4_air_implies_verifyBoundHop3Transparent
    {H : WhirHashOracle} {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {cfg : WhirVerConfig} {dag : Array DagEntry} {innerVk claim hop3Vk : Digest64}
    (T : ChronWhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) cfg dag)
    (hScheduleSound : ∀ tape maxSteps,
      DagSatisfied dag tape.dagRegs →
      runWhirVerFsm cfg.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg.memSize maxSteps tape = some true →
      hop3VkDigest64With H hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith H hop3Cfg hop3Params innerVk claim hop3Env = true) :
    hop3VkDigest64With H hop3Params innerVk = hop3Vk ∧
    ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      verifyBoundHop3TransparentForProgWith H hop3Cfg hop3Params innerVk claim hop3Env = true ∧
      unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
      verifyAirSectionTransparentWith H hop3Params
        (hop3PubIoBytes innerVk claim)
        (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
      extractWhirRoot0 whirBody = some outer.root0 ∧
      Cryptix.CertiWHIR.verifyTransparentMultiWith H hop3Params outer.zWhir outer.targets whirBody = true := by
  obtain ⟨tape, steps, hdag, hrun⟩ := chron_whirVerAir_sound T
  obtain ⟨hvk, hop3Env, hhop3⟩ := hScheduleSound tape (steps + 1) hdag hrun
  obtain ⟨_, _, _, _, airSection, whirBody, outer, hunp, hair, hroot, hwhir⟩ :=
    verifyBoundHop3TransparentForProgWith_binds_root0_and_whir H hop3Cfg hop3Params innerVk claim hop3Env hhop3
  exact ⟨hvk, hop3Env, airSection, whirBody, outer, hhop3, hunp, hair, hroot, hwhir⟩

/-- **Compositional Chronological `Hop 4` → `Cryptix.CertiWHIR.verifyTransparentMulti` Soundness.** -/
theorem chron_hop4_air_implies_verifyTransparentMulti
    {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {cfg : WhirVerConfig} {dag : Array DagEntry} {innerVk claim hop3Vk : Digest64}
    (T : ChronWhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) cfg dag)
    (hScheduleSound : ∀ tape maxSteps,
      DagSatisfied dag tape.dagRegs →
      runWhirVerFsm cfg.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg hop3Params innerVk claim hop3Env = true) :
    hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
    ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
      Cryptix.CertiWHIR.verifyTransparentMulti hop3Params zWhir targets hop3Body = true := by
  obtain ⟨hvk, _, _, whirBody, outer, _, _, _, _, hwhir⟩ :=
    chron_hop4_air_implies_verifyBoundHop3Transparent (H := blake2bWhirOracle) T hScheduleSound
  exact ⟨hvk, whirBody, outer.zWhir, outer.targets, hwhir⟩

/-- **Compositional Chronological 2-Hop Bridge Soundness (`Hop 4b ZK → Hop 4a Trans → Hop 3`).** -/
theorem chron_hop4_bridge_zk_implies_verifyTransparentMulti
    {preset : Hop4Preset} {hop3Params : WhirParams} {hop3Cfg : CoreProgramConfig}
    {cfg4b cfg4a : WhirVerConfig} {dag4b dag4a : Array DagEntry}
    {innerVk claim hop3Vk hop4aVk : Digest64}
    (T4b : ChronWhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) cfg4b dag4b)
    (h4bSound : ∀ tape maxSteps,
      DagSatisfied dag4b tape.dagRegs →
      runWhirVerFsm cfg4b.phaseTable (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) cfg4b.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
      ∃ (hop4aEnv : ByteArray) (_ : ChronWhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) cfg4a dag4a),
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true)
    (h4aSound : ∀ tape maxSteps,
      DagSatisfied dag4a tape.dagRegs →
      runWhirVerFsm cfg4a.phaseTable (hop4PubIoMap innerVk claim hop3Vk) cfg4a.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg hop3Params innerVk claim hop3Env = true) :
    hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
    hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
    (∃ hop4aEnv : ByteArray,
      verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
        (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true) ∧
    ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
      Cryptix.CertiWHIR.verifyTransparentMulti hop3Params zWhir targets hop3Body = true := by
  obtain ⟨tape4b, steps4b, hdag4b, hrun4b⟩ := chron_whirVerAir_sound T4b
  obtain ⟨h3vk, h4avk, hop4aEnv, T4a, h4aAccept⟩ := h4bSound tape4b (steps4b + 1) hdag4b hrun4b
  obtain ⟨_, hop3Body, zWhir, targets, h3whir⟩ :=
    chron_hop4_air_implies_verifyTransparentMulti T4a h4aSound
  exact ⟨h3vk, h4avk, ⟨hop4aEnv, h4aAccept⟩, hop3Body, zWhir, targets, h3whir⟩

/-! ## 2. `phaseTableWellFormed`, `whirVerFsmEdge`, `TAG_FSM_EXEC` Flow & `TAG_MEM_INIT` Chain -/

/-- Static well-formedness of a committed `PhaseProgLut(2048)` table `table`:
every instruction has valid opcode `< 39`, valid next-state target `< fsmHaltSentinel`,
`opChSplitU64` (`op = 25`) uses a valid mode constant `p0 ∈ {1, 2, 3}`, and
`opChMrkMergeSib1` (`op = 28`) uses a valid sibling-side bit `p1 ∈ {0, 1}`. -/
def phaseTableWellFormed (table : Array PhaseEntry) : Prop :=
  table.size ≤ phaseLutSize ∧
  ∀ i (hi : i < table.size),
    (table[i]'hi).op < 39 ∧ (table[i]'hi).nxt < fsmHaltSentinel ∧
    ((table[i]'hi).op = opChSplitU64 →
      (table[i]'hi).p0 = Goldilocks.ofNat splitModeU32 ∨
      (table[i]'hi).p0 = Goldilocks.ofNat splitModeByte ∨
      (table[i]'hi).p0 = Goldilocks.ofNat splitModeBit) ∧
    ((table[i]'hi).op = opChMrkMergeSib1 →
      (table[i]'hi).p1 = 0 ∨ (table[i]'hi).p1 = 1)

/-- Soundness of the kernel-decidable checker `checkPhaseTableWellFormed`. -/
theorem checkPhaseTableWellFormed_sound {table : Array PhaseEntry}
    (h : checkPhaseTableWellFormed table = true) : phaseTableWellFormed table := by
  unfold checkPhaseTableWellFormed at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have he := h.2 (table[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  unfold checkPhaseEntryWf at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  refine ⟨he.1.1.1, he.1.1.2, fun h25 => ?_, fun h28 => ?_⟩
  · have h3 := he.1.2
    simp only [h25, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h3
    rcases h3 with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · have h4 := he.2
    simp only [h28, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h4
    exact h4

/-- Next-state `eNext` vector emitted on `TAG_FSM_EXEC` by each of the 4 FSM chips. -/
def fsmEn (md : WhirVerRowMode) (w : MacroRow Goldilocks) : Fin 5 → Goldilocks :=
  match md with
  | .sFsmMathA =>
    let keepE := w 2 15 + w 2 17 + w 2 19 + w 1 2
    fun k => (1 - keepE) * w 0 ⟨15 + k.val, by omega⟩ + keepE * w 2 ⟨k.val, by omega⟩
  | .sFsmMathB =>
    let keepE := w 2 18 + (w 1 2 + w 1 9)
    fun k => (1 - keepE) * w 0 ⟨15 + k.val, by omega⟩ + keepE * w 2 ⟨k.val, by omega⟩
  | .sFsmMerkle =>
    let keepEBase := w 2 14 + w 2 15 + w 2 16 + w 1 9
    fun k =>
      let addOne : Goldilocks := if k.val == 0 then w 2 15 else 0
      keepEBase * w 2 ⟨k.val, by omega⟩ + addOne +
      w 2 17 * w 0 ⟨15 + k.val, by omega⟩ + w 2 18 * w 0 ⟨k.val, by omega⟩
  | .sFsmCh =>
    let oh := fsmChOh w
    let eB04 := oh ⟨0, by decide⟩ + oh ⟨3, by decide⟩
    let eMrg := oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩
    let eMrk := oh ⟨10, by decide⟩
    let ePop := oh ⟨12, by decide⟩
    let eRot := oh ⟨13, by decide⟩
    let eSet0 := oh ⟨18, by decide⟩
    let eKeep := (1 : Goldilocks) - eB04 - eMrg - eMrk - ePop - eRot - eSet0
    fun k =>
      match k.val with
      | 0 => eKeep * w 2 0 + (eB04 + ePop) * w 0 0 + eMrg + eMrk * w 0 1 + eRot * w 2 1 + eSet0 * w 1 5
      | 1 => eKeep * w 2 1 + (eB04 + ePop) * w 0 1 + eMrg * w 2 5 + eMrk * (w 0 2 + 1) + eRot * w 2 2
      | 2 => eKeep * w 2 2 + (eB04 + ePop) * w 0 2 + oh ⟨7, by decide⟩ * w 2 2 + oh ⟨9, by decide⟩ * w 2 1 + eMrk * w 0 3 + eRot * w 2 3
      | 3 => eKeep * w 2 3 + (eB04 + ePop) * w 0 3 + oh ⟨7, by decide⟩ * w 2 3 + (oh ⟨9, by decide⟩ * (w 2 2 - w 1 19)) * inv2Base + eMrk * w 0 4 + eRot * w 2 4
      | _ => eKeep * w 2 4 + ePop * w 0 4 + eRot * w 1 5
  | _ => fun _ => 0

/-- Next-state `yNext` vector emitted on `TAG_FSM_EXEC` by each of the 4 FSM chips. -/
def fsmYn (md : WhirVerRowMode) (w : MacroRow Goldilocks) : Fin 5 → Goldilocks :=
  match md with
  | .sFsmMathA =>
    fun k => w 2 15 * w 0 ⟨15 + k.val, by omega⟩ + (1 - w 2 15) * w 2 ⟨5 + k.val, by omega⟩
  | .sFsmMathB =>
    fun k => w 2 18 * w 0 ⟨15 + k.val, by omega⟩ + (1 - w 2 18) * w 2 ⟨5 + k.val, by omega⟩
  | .sFsmMerkle =>
    fun k => (1 - w 1 2) * w 2 ⟨5 + k.val, by omega⟩
  | .sFsmCh =>
    let oh := fsmChOh w
    let eMrg := oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩
    fun k => if k.val == 0 then w 2 5 + Goldilocks.ofNat 26 * eMrg else w 2 ⟨5 + k.val, by omega⟩
  | _ => fun _ => 0

/-- Extract the `TAG_FSM_EXEC` edge `(u, v, w)` for any FSM row `g` (`s_FsmMathA | s_FsmMathB | s_FsmMerkle | s_FsmCh`). -/
def whirVerFsmEdge {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) (g : Fin (2 ^ (m - 2))) :
    Option (FsmExecVertex × FsmExecVertex × MacroRow Goldilocks) :=
  let w := W g
  let md := whirVerRowModeOf w
  match md with
  | .sFsmMathA | .sFsmMathB | .sFsmMerkle | .sFsmCh =>
    let en := fsmEn md w
    let yn := fsmYn md w
    some (
      { step := (w 1 0).toNat, st := (w 1 1).toNat,
        idx := w 1 3, j := w 1 4, a0 := w 1 5, a1 := w 1 6,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩,
        y := ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ },
      { step := (w 1 7).toNat, st := (w 1 8).toNat,
        idx := w 1 10, j := w 1 11, a0 := w 1 12, a1 := w 1 13,
        e := ⟨en 0, en 1, en 2, en 3, en 4⟩,
        y := ⟨yn 0, yn 1, yn 2, yn 3, yn 4⟩ },
      w)
  | _ => none

/-- Canonical `16`-element `Goldilocks` bus tuple encoding an `FsmExecVertex`. -/
def fsmVertexVals (x : FsmExecVertex) : List Goldilocks :=
  [Goldilocks.ofNat x.step, Goldilocks.ofNat x.st, x.idx, x.j, x.a0, x.a1,
   x.e.c0, x.e.c1, x.e.c2, x.e.c3, x.e.c4, x.y.c0, x.y.c1, x.y.c2, x.y.c3, x.y.c4]

private theorem fsmVertexVals_inj {x y : FsmExecVertex}
    (hx : x.step < Goldilocks.order ∧ x.st < Goldilocks.order)
    (hy : y.step < Goldilocks.order ∧ y.st < Goldilocks.order)
    (heq : fsmVertexVals x = fsmVertexVals y) : x = y := by
  unfold fsmVertexVals at heq
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨hs, hst, hi, hj, ha0, ha1, he0, he1, he2, he3, he4, hy0, hy1, hy2, hy3, hy4⟩
  cases x with | mk xs xst xi xj xa0 xa1 xe xy =>
  cases y with | mk ys yst yi yj ya0 ya1 ye yy =>
  cases xe; cases ye; cases xy; cases yy
  dsimp only at hs hst hi hj ha0 ha1 he0 he1 he2 he3 he4 hy0 hy1 hy2 hy3 hy4 hx hy
  have h1 := gl_ofNat_inj_of_lt hx.1 hy.1 hs
  have h2 := gl_ofNat_inj_of_lt hx.2 hy.2 hst
  subst h1; subst h2; subst hi; subst hj; subst ha0; subst ha1
  subst he0; subst he1; subst he2; subst he3; subst he4
  subst hy0; subst hy1; subst hy2; subst hy3; subst hy4; rfl

private theorem wv_glNetFlowInt_append (l1 l2 : List GlBusItem) (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt (l1 ++ l2) tag vals = glNetFlowInt l1 tag vals + glNetFlowInt l2 tag vals := by
  unfold glNetFlowInt; rw [List.filter_append, List.map_append, List.sum_append]

private theorem wv_glNetFlowInt_flatMap {α : Type*} (l : List α) (f : α → List GlBusItem)
    (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt (l.flatMap f) tag vals = (l.map fun x => glNetFlowInt (f x) tag vals).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih => rw [List.flatMap_cons, wv_glNetFlowInt_append, List.map_cons, List.sum_cons, ih]

private theorem wv_glNetFlowInt_eq_zero_of_all_ne_tag {l : List GlBusItem} {tag : ℕ}
    {vals : List Goldilocks} (hne : ∀ it ∈ l, it.2.1 ≠ tag) :
    glNetFlowInt l tag vals = 0 := by
  unfold glNetFlowInt
  have hf : l.filter (fun it => decide (it.2.1 = tag ∧ it.2.2 = vals)) = [] := by
    rw [List.filter_eq_nil_iff]; intro it hit; simp [hne it hit]
  rw [hf]; rfl

private theorem wv_glSignInt_one : glSignInt (1 : Goldilocks) = 1 := rfl
private theorem wv_glSignInt_neg_one : glSignInt (-1 : Goldilocks) = -1 := by decide
private theorem wv_glSignInt_zero : glSignInt (0 : Goldilocks) = 0 := by decide

private theorem wv_gl_two_item_flow (P Q : Prop) [Decidable P] [Decidable Q] (a b : GlBusItem)
    (ha : glSignInt a.1 = 1) (hb : glSignInt b.1 = -1) :
    (List.map (fun it : GlBusItem => glSignInt it.1)
      (if P then a :: (if Q then [b] else []) else if Q then [b] else [])).sum =
    (if P then (1 : ℤ) else 0) - (if Q then (1 : ℤ) else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq, ha, hb]

private theorem wv_gl_toZMod_eq_natCast_toNat (x : Goldilocks) :
    x.toZMod = (x.toNat : GoldilocksField) := by
  rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]

private theorem wv_gl_sum_toZMod (xs : List Goldilocks) :
    xs.sum.toZMod = (xs.map Goldilocks.toZMod).sum := by
  induction xs with
  | nil => exact Goldilocks.toZMod_zero
  | cons a tl ih => rw [List.sum_cons, List.map_cons, List.sum_cons, Goldilocks.toZMod_add, ih]

theorem wv_gl_sum_fin7_eq (f : Fin 7 → Goldilocks) :
    ((List.finRange 7).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  apply toZMod_injective
  rw [wv_gl_sum_toZMod, show List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Goldilocks.toZMod_add]
  ring

theorem whirVerFsmEdge_lt {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {g : Fin (2 ^ (m - 2))} {e : FsmExecVertex × FsmExecVertex × MacroRow Goldilocks}
    (he : whirVerFsmEdge W g = some e) :
    (e.1.step < Goldilocks.order ∧ e.1.st < Goldilocks.order) ∧
    (e.2.1.step < Goldilocks.order ∧ e.2.1.st < Goldilocks.order) ∧
    e.2.2 = W g := by
  unfold whirVerFsmEdge at he; dsimp only at he
  cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at he
  all_goals try (cases he; done)
  all_goals
    cases Option.some.inj he
    exact ⟨⟨Goldilocks.toNat_lt_order _, Goldilocks.toNat_lt_order _⟩,
           ⟨Goldilocks.toNat_lt_order _, Goldilocks.toNat_lt_order _⟩, rfl⟩

theorem whirVerFsmEdge_some_iff {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {g : Fin (2 ^ (m - 2))} :
    (whirVerFsmEdge W g).isSome = true ↔
      whirVerRowModeOf (W g) = .sFsmMathA ∨ whirVerRowModeOf (W g) = .sFsmMathB ∨
      whirVerRowModeOf (W g) = .sFsmMerkle ∨ whirVerRowModeOf (W g) = .sFsmCh := by
  unfold whirVerFsmEdge; dsimp only
  cases whirVerRowModeOf (W g) <;> simp

/-- Helper: `glNetFlowInt` of `negSignedPubGlItems (digest64SignedPubEntries base d)` vanishes on non-`tagPubIo` tags. -/
private theorem glNetFlowInt_digest64_ne_pubIo {tag : ℕ} (hne : tagPubIo ≠ tag)
    (base : ℕ) (d : Digest64) (vals : List Goldilocks) :
    glNetFlowInt (negSignedPubGlItems (digest64SignedPubEntries base d)) tag vals = 0 := by
  apply wv_glNetFlowInt_eq_zero_of_all_ne_tag
  intro it hit; unfold negSignedPubGlItems digest64SignedPubEntries at hit
  rcases List.mem_map.mp hit with ⟨e, he, rfl⟩
  rw [Array.toList_map] at he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩
  dsimp only [signedPubEntryToGl]; exact hne

/-- Standalone boundary-entry net flow on any non-`TAG_PUB_IO` tag (`tagFsmExec`, `tagMemInit`, etc.). -/
private theorem whirVer_pub_netFlowInt_ne_pubIo (cfg : WhirVerConfig)
    (innerVk claim hop3Vk : Digest64) (hop4aVk? : Option Digest64)
    (tag : ℕ) (htag : tagPubIo ≠ tag) (vals : List Goldilocks) :
    glNetFlowInt (negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)) tag vals =
    glNetFlowInt
      [(1, tagFsmExec, fsmVertexVals FsmExecVertex.init),
       (-1, tagFsmExec, fsmVertexVals FsmExecVertex.halt),
       (1, tagRomChain, [0]),
       (-1, tagRomChain, [Goldilocks.ofNat cfg.dagLen]),
       (1, tagMemInit, [0]),
       (-1, tagMemInit, [Goldilocks.ofNat cfg.memSize])] tag vals := by
  have hd := fun b d => glNetFlowInt_digest64_ne_pubIo htag b d vals
  unfold negSignedPubGlItems at hd
  have hTail : glNetFlowInt (negSignedPubGlItems (whirVerBoundaryEntries cfg)) tag vals =
      glNetFlowInt
        [(1, tagFsmExec, fsmVertexVals FsmExecVertex.init),
         (-1, tagFsmExec, fsmVertexVals FsmExecVertex.halt),
         (1, tagRomChain, [0]),
         (-1, tagRomChain, [Goldilocks.ofNat cfg.dagLen]),
         (1, tagMemInit, [0]),
         (-1, tagMemInit, [Goldilocks.ofNat cfg.memSize])] tag vals := by
    unfold negSignedPubGlItems whirVerBoundaryEntries
    dsimp only
    rw [Array.toList_append, List.map_append, wv_glNetFlowInt_append, hd romIoBaseFixed cfg.innerDagDigest64, zero_add]
    have h7 : (#[
        ({ mult := 1, tag := tagPubIo, vals := [ext5OfNat (romIoBaseFixed + 4), ext5OfNat (cfg.dagLen / 8 - 1), GoldilocksExt5.zero, GoldilocksExt5.zero, GoldilocksExt5.zero] } : SignedPubEntry),
        { mult := -1, tag := tagFsmExec, vals := List.replicate 16 GoldilocksExt5.zero },
        { mult := 1, tag := tagFsmExec, vals := GoldilocksExt5.zero :: ext5OfNat fsmHaltSentinel :: List.replicate 14 GoldilocksExt5.zero },
        { mult := -1, tag := tagRomChain, vals := [GoldilocksExt5.zero] },
        { mult := 1, tag := tagRomChain, vals := [ext5OfNat cfg.dagLen] },
        { mult := -1, tag := tagMemInit, vals := [GoldilocksExt5.zero] },
        { mult := 1, tag := tagMemInit, vals := [ext5OfNat cfg.memSize] }]).toList.map signedPubEntryToGl =
        (-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (cfg.dagLen / 8 - 1), 0, 0, 0]) ::
        [(1, tagFsmExec, fsmVertexVals FsmExecVertex.init),
         (-1, tagFsmExec, fsmVertexVals FsmExecVertex.halt),
         (1, tagRomChain, [0]),
         (-1, tagRomChain, [Goldilocks.ofNat cfg.dagLen]),
         (1, tagMemInit, [0]),
         (-1, tagMemInit, [Goldilocks.ofNat cfg.memSize])] := by
      simp only [List.map_cons, List.map_nil, signedPubEntryToGl, ext5OfNat, GoldilocksExt5.zero,
        GoldilocksExt5.embed, List.map_replicate, fsmVertexVals, FsmExecVertex.init, FsmExecVertex.halt,
        show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
      rfl
    rw [h7, glNetFlowInt_cons]
    simp only [htag, false_and, ↓reduceIte, zero_add]
  unfold negSignedPubGlItems hop4WhirVerSignedPubEntriesOpt
  dsimp only
  rw [Array.toList_append, List.map_append, wv_glNetFlowInt_append,
      Array.toList_append, List.map_append, wv_glNetFlowInt_append,
      Array.toList_append, List.map_append, wv_glNetFlowInt_append,
      Array.toList_append, List.map_append, wv_glNetFlowInt_append,
      hd 0 innerVk, hd 4 claim, hd 8 hop3Vk]
  cases hop4aVk? with
  | none =>
    rw [show glNetFlowInt ((#[] : Array SignedPubEntry).toList.map signedPubEntryToGl) tag vals = 0 from rfl,
        zero_add, zero_add, zero_add, zero_add]
    exact hTail
  | some h4a =>
    rw [hd 12 h4a, zero_add, zero_add, zero_add, zero_add]
    exact hTail

/-- **`TAG_FSM_EXEC` Exact Flow Conservation (`WhirVerAir`):**
On ANY `WhirVerAirBusCtx` for `hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?`,
the extracted FSM row edges satisfy exact unit DAG flow (`init = 1, halt = -1, mid = 0`)! -/
theorem whirVer_fsmExec_flow_sound {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?)) :
    let fsmRows := (List.finRange (2 ^ (m - 2))).filterMap (whirVerFsmEdge W)
    let edges := fsmRows.map fun e => (e.1, e.2.1)
    edgeNetFlow edges FsmExecVertex.init = 1 ∧
    edgeNetFlow edges FsmExecVertex.halt = -1 ∧
    ∀ x, x ≠ FsmExecVertex.init → x ≠ FsmExecVertex.halt → edgeNetFlow edges x = 0 := by
  intro fsmRows edges
  have hunit : ∀ it ∈ whirVerTraceBusItems cfg.phaseTable W ++
        negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?),
      it.2.1 = tagFsmExec → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
    intro it hit htag
    rcases List.mem_append.mp hit with htr | hpub
    · rcases List.mem_flatMap.mp htr with ⟨g, _, hm⟩
      unfold whirVerRowBusItems at hm; dsimp only at hm
      cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hm
      · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hm)
      · unfold fsmMathABusItems fsmHeaderBusItems at hm
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
        all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      · unfold fsmMerkleBusItems fsmHeaderBusItems at hm
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
        all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      · unfold fsmMathBBusItems fsmHeaderBusItems at hm
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
        all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      · unfold fsmChBusItems fsmHeaderBusItems at hm
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl) |
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hm)
    · unfold negSignedPubGlItems at hpub
      rcases List.mem_map.mp hpub with ⟨e, he, rfl⟩
      dsimp only [signedPubEntryToGl]
      by_cases h1 : e.mult = 1
      · simp [h1]
      · simp [h1]
  have hFlowAt : ∀ x : FsmExecVertex,
      x.step < Goldilocks.order → x.st < Goldilocks.order →
      edgeNetFlow edges x =
        (if x = FsmExecVertex.init then (1 : ℤ) else 0) -
        (if x = FsmExecVertex.halt then (1 : ℤ) else 0) := by
    intro x hxs hxst
    have h0 : glNetFlowInt (whirVerTraceBusItems cfg.phaseTable W ++
        negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
        tagFsmExec (fsmVertexVals x) = 0 :=
      glBus_netFlowInt_eq_zero C.hwt C.hBal C.bus_length_lt tagFsmExec (by decide)
        (fsmVertexVals x) rfl (fun it hit ht _ => hunit it hit ht)
    rw [wv_glNetFlowInt_append] at h0
    unfold whirVerTraceBusItems at h0
    rw [wv_glNetFlowInt_flatMap] at h0
    have hpub : glNetFlowInt (negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
        tagFsmExec (fsmVertexVals x) =
        (if x = FsmExecVertex.init then (1 : ℤ) else 0) -
        (if x = FsmExecVertex.halt then (1 : ℤ) else 0) := by
      rw [whirVer_pub_netFlowInt_ne_pubIo cfg innerVk claim hop3Vk hop4aVk? tagFsmExec (by decide)]
      have hinitEq : fsmVertexVals FsmExecVertex.init = fsmVertexVals x ↔ x = FsmExecVertex.init :=
        ⟨fun h => (fsmVertexVals_inj ⟨by unfold Goldilocks.order; decide, by unfold Goldilocks.order; decide⟩ ⟨hxs, hxst⟩ h).symm,
         fun h => h ▸ rfl⟩
      have hhaltEq : fsmVertexVals FsmExecVertex.halt = fsmVertexVals x ↔ x = FsmExecVertex.halt :=
        ⟨fun h => (fsmVertexVals_inj ⟨by unfold Goldilocks.order; decide, by dsimp only [FsmExecVertex.halt, fsmHaltSentinel, pcHaltSentinel]; unfold Goldilocks.order; decide⟩ ⟨hxs, hxst⟩ h).symm,
         fun h => h ▸ rfl⟩
      simp only [glNetFlowInt_cons, show glNetFlowInt [] tagFsmExec (fsmVertexVals x) = 0 from rfl,
        show tagRomChain ≠ tagFsmExec by decide, show tagMemInit ≠ tagFsmExec by decide,
        false_and, true_and, ↓reduceIte,
        wv_glSignInt_one, wv_glSignInt_neg_one, add_zero, hinitEq, hhaltEq]
      by_cases hi : x = FsmExecVertex.init <;> by_cases hh : x = FsmExecVertex.halt <;>
        simp only [hi, hh, ↓reduceIte] <;> decide
    have hrow : ∀ g : Fin (2 ^ (m - 2)),
        glNetFlowInt (whirVerRowBusItems cfg.phaseTable W g) tagFsmExec (fsmVertexVals x) =
        match whirVerFsmEdge W g with
        | none => 0
        | some (u, v, _) => (if v = x then (1 : ℤ) else 0) - (if u = x then (1 : ℤ) else 0) := fun g => by
      have hother : ∀ {l : List GlBusItem}, (∀ it ∈ l, it.2.1 ≠ tagFsmExec) →
          glNetFlowInt l tagFsmExec (fsmVertexVals x) = 0 := fun hne => wv_glNetFlowInt_eq_zero_of_all_ne_tag hne
      have hFsmRow : ∀ (en yn : Fin 5 → Goldilocks) (tail : List GlBusItem)
          (htail : ∀ it ∈ tail, it.2.1 ≠ tagFsmExec),
          let u : FsmExecVertex :=
            { step := (W g 1 0).toNat, st := (W g 1 1).toNat,
              idx := W g 1 3, j := W g 1 4, a0 := W g 1 5, a1 := W g 1 6,
              e := ⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩,
              y := ⟨W g 2 5, W g 2 6, W g 2 7, W g 2 8, W g 2 9⟩ }
          let v : FsmExecVertex :=
            { step := (W g 1 7).toNat, st := (W g 1 8).toNat,
              idx := W g 1 10, j := W g 1 11, a0 := W g 1 12, a1 := W g 1 13,
              e := ⟨en 0, en 1, en 2, en 3, en 4⟩,
              y := ⟨yn 0, yn 1, yn 2, yn 3, yn 4⟩ }
          glNetFlowInt (fsmHeaderBusItems (W g) en yn ++ tail) tagFsmExec (fsmVertexVals x) =
            (if v = x then (1 : ℤ) else 0) - (if u = x then (1 : ℤ) else 0) := by
        intro en yn tail htail u v
        rw [wv_glNetFlowInt_append, hother htail, add_zero]
        unfold fsmHeaderBusItems
        have huVals : [W g 1 0, W g 1 1, W g 1 3, W g 1 4, W g 1 5, W g 1 6,
            W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4, W g 2 5, W g 2 6, W g 2 7, W g 2 8, W g 2 9] =
            fsmVertexVals u := by
          unfold fsmVertexVals; dsimp only [u]; rw [gl_toNat_ofNat_self, gl_toNat_ofNat_self]
        have hvVals : [W g 1 7, W g 1 8, W g 1 10, W g 1 11, W g 1 12, W g 1 13,
            en 0, en 1, en 2, en 3, en 4, yn 0, yn 1, yn 2, yn 3, yn 4] =
            fsmVertexVals v := by
          unfold fsmVertexVals; dsimp only [v]; rw [gl_toNat_ofNat_self, gl_toNat_ofNat_self]
        have huIff : fsmVertexVals u = fsmVertexVals x ↔ u = x :=
          ⟨fsmVertexVals_inj ⟨Goldilocks.toNat_lt_order _, Goldilocks.toNat_lt_order _⟩ ⟨hxs, hxst⟩, fun h => h ▸ rfl⟩
        have hvIff : fsmVertexVals v = fsmVertexVals x ↔ v = x :=
          ⟨fsmVertexVals_inj ⟨Goldilocks.toNat_lt_order _, Goldilocks.toNat_lt_order _⟩ ⟨hxs, hxst⟩, fun h => h ▸ rfl⟩
        simp only [glNetFlowInt_cons, show glNetFlowInt [] tagFsmExec (fsmVertexVals x) = 0 from rfl,
          show tagPhaseCfg ≠ tagFsmExec by decide, show tagXor ≠ tagFsmExec by decide,
          false_and, true_and, ↓reduceIte, huVals, hvVals, huIff, hvIff,
          wv_glSignInt_one, wv_glSignInt_neg_one, add_zero]
        by_cases hu : u = x <;> by_cases hv : v = x <;> simp [hu, hv]
      unfold whirVerRowBusItems whirVerFsmEdge; dsimp only
      cases hmd : whirVerRowModeOf (W g)
      · exact hother (fun _ hi => glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hi)
      · exact hFsmRow (fsmEn .sFsmMathA (W g)) (fsmYn .sFsmMathA (W g)) _ (fun it hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))
      · exact hFsmRow (fsmEn .sFsmMerkle (W g)) (fsmYn .sFsmMerkle (W g)) _ (fun it hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))
      · exact hFsmRow (fsmEn .sFsmMathB (W g)) (fsmYn .sFsmMathB (W g)) _ (fun it hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))
      · exact hFsmRow (fsmEn .sFsmCh (W g)) (fsmYn .sFsmCh (W g)) _ (fun it hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))
      · exact hother (fun _ hi => glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (sMemBusItems_inTags _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (dPackBusItems_inTags _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (dChainBusItems_inTags _) (by decide) hi)
      · exact hother (fun _ hi => glBusInTags_ne (dPubBusItems_inTags _) (by decide) hi)
    have hsum : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.map fun g => glNetFlowInt (whirVerRowBusItems cfg.phaseTable W g) tagFsmExec (fsmVertexVals x)).sum =
        -edgeNetFlow ((l.filterMap (whirVerFsmEdge W)).map fun e => (e.1, e.2.1)) x := by
      intro l; induction l with
      | nil => simp [edgeNetFlow]
      | cons g tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filterMap_cons, hrow g, ih]
        cases whirVerFsmEdge W g with
        | none => simp
        | some e =>
          rcases e with ⟨u, v, w⟩
          simp only [List.map_cons, edgeNetFlow, List.filter_cons]
          by_cases hu : u = x <;> by_cases hv : v = x <;> simp [hu, hv] <;> omega
    rw [hsum, hpub] at h0
    dsimp only [edges, fsmRows]; omega
  have hneIH : FsmExecVertex.init ≠ FsmExecVertex.halt := by
    intro h; have := congrArg FsmExecVertex.st h
    dsimp [FsmExecVertex.init, FsmExecVertex.halt, fsmHaltSentinel, pcHaltSentinel] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · simpa [hneIH] using hFlowAt FsmExecVertex.init (by unfold Goldilocks.order; decide) (by unfold Goldilocks.order; decide)
  · simpa [hneIH.symm] using hFlowAt FsmExecVertex.halt (by unfold Goldilocks.order; decide)
      (by dsimp only [FsmExecVertex.halt, fsmHaltSentinel, pcHaltSentinel]; unfold Goldilocks.order; decide)
  · intro x h1 h2
    by_cases hOrd : x.step < Goldilocks.order ∧ x.st < Goldilocks.order
    · simpa [h1, h2] using hFlowAt x hOrd.1 hOrd.2
    · have hf1 : (edges.filter fun e => decide (e.1 = x)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]
        rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hm, rfl⟩
        rcases List.mem_filterMap.mp hm with ⟨g, _, hge⟩
        intro hEq; subst hEq; exact hOrd (whirVerFsmEdge_lt hge).1
      have hf2 : (edges.filter fun e => decide (e.2 = x)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]
        rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hm, rfl⟩
        rcases List.mem_filterMap.mp hm with ⟨g, _, hge⟩
        intro hEq; subst hEq; exact hOrd (whirVerFsmEdge_lt hge).2.1
      unfold edgeNetFlow; rw [hf1, hf2]; rfl

/-- **`TAG_MEM_INIT` Unique Address Chain (`0 → cfg.memSize`) on `WhirVerAirBusCtx`:**
Every `s_Mem` row has `addr < 65536` and `finalTs < 2^24`, and there is a UNIQUE `s_Mem` row
for every `a < cfg.memSize` and ZERO for `a ≥ cfg.memSize`! -/
theorem whirVer_sMem_unique_chain {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hValid : cfg.isValid = true) :
    (∀ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sMem →
      (W g 0 0).toNat < 65536 ∧ (W g 0 3).toNat < 2 ^ 24) ∧
    (∀ a : ℕ, ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (whirVerRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a)).length =
      if a < cfg.memSize then 1 else 0) := by
  have hcfg := whirVerConfig_isValid_unpack hValid
  have hMemPos : 0 < cfg.memSize := by omega
  have hMemLe : cfg.memSize ≤ 65536 := hcfg.2.2.2.2.1
  have hFields : ∀ g : Fin (2 ^ (m - 2)), whirVerRowModeOf (W g) = .sMem →
      (W g 0 0).toNat < 65536 ∧ (W g 0 3).toNat < 2 ^ 24 := fun g hmd => by
    have hsm := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
    have hitems : whirVerRowBusItems cfg.phaseTable W g = sMemBusItems (W g) := by
      unfold whirVerRowBusItems; dsimp only; rw [hmd]
    have hX := fun {x : Goldilocks} (hx : (1, tagXor, [x, 0, x]) ∈ sMemBusItems (W g)) =>
      (C.hXorSound (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hitems ▸ hx⟩)).1
    have hb1 : (W g 0 1).toNat < 256 := hX (by unfold sMemBusItems; simp)
    have hb2 : (W g 0 2).toNat < 256 := hX (by unfold sMemBusItems; simp)
    have hb4 : (W g 0 4).toNat < 256 := hX (by unfold sMemBusItems; simp)
    have hb5 : (W g 0 5).toNat < 256 := hX (by unfold sMemBusItems; simp)
    have hb6 : (W g 0 6).toNat < 256 := hX (by unfold sMemBusItems; simp)
    have hr0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsm (C.hSMemRes g _ (by
      unfold sMemResidualsWith; exact List.mem_cons_self)))
    have hr1 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsm (C.hSMemRes g _ (by
      unfold sMemResidualsWith; exact List.mem_cons_of_mem _ List.mem_cons_self)))
    have h0Eq : W g 0 0 = Goldilocks.ofNat ((W g 0 1).toNat + 256 * (W g 0 2).toNat) :=
      hr0.trans (toZMod_injective (by
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat,
            wv_gl_toZMod_eq_natCast_toNat, wv_gl_toZMod_eq_natCast_toNat]; push_cast; rfl))
    have h3Eq : W g 0 3 = Goldilocks.ofNat ((W g 0 4).toNat + 256 * (W g 0 5).toNat + 65536 * (W g 0 6).toNat) :=
      hr1.trans (toZMod_injective (by
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
            toZMod_fieldOfNat, toZMod_fieldOfNat, toZMod_ofNat,
            wv_gl_toZMod_eq_natCast_toNat, wv_gl_toZMod_eq_natCast_toNat, wv_gl_toZMod_eq_natCast_toNat]
        push_cast; rfl))
    rw [h0Eq, h3Eq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega),
        gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
    exact ⟨by omega, by omega⟩
  refine ⟨hFields, ?_⟩
  let edges : List (ℕ × ℕ) :=
    ((List.finRange (2 ^ (m - 2))).filter fun g => decide (whirVerRowModeOf (W g) = .sMem)).map
      fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)
  have hunit : ∀ it ∈ whirVerTraceBusItems cfg.phaseTable W ++
        negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?),
      it.2.1 = tagMemInit → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
    intro it hit htag
    rcases List.mem_append.mp hit with htr | hpub
    · rcases List.mem_flatMap.mp htr with ⟨g, _, hm⟩
      unfold whirVerRowBusItems at hm; dsimp only at hm
      cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at hm
      · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hm)
      · unfold sMemBusItems at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hm)
      · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hm)
    · unfold negSignedPubGlItems at hpub
      rcases List.mem_map.mp hpub with ⟨e, _, rfl⟩
      dsimp only [signedPubEntryToGl]
      by_cases h1 : e.mult = 1 <;> simp [h1]
  have hFlow : ∀ v : ℕ, edgeNetFlow edges v =
      (if v = 0 then (1 : ℤ) else 0) - (if v = cfg.memSize then (1 : ℤ) else 0) := by
    intro v
    by_cases hv : v ≤ 65536
    · have hvOrd : v < Goldilocks.order := by unfold Goldilocks.order; omega
      have h0 : glNetFlowInt (whirVerTraceBusItems cfg.phaseTable W ++
          negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
          tagMemInit [Goldilocks.ofNat v] = 0 :=
        glBus_netFlowInt_eq_zero C.hwt C.hBal C.bus_length_lt tagMemInit (by decide)
          [Goldilocks.ofNat v] rfl (fun it hit ht _ => hunit it hit ht)
      rw [wv_glNetFlowInt_append] at h0; unfold whirVerTraceBusItems at h0; rw [wv_glNetFlowInt_flatMap] at h0
      have hpub : glNetFlowInt (negSignedPubGlItems (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
          tagMemInit [Goldilocks.ofNat v] =
          (if v = 0 then (1 : ℤ) else 0) - (if v = cfg.memSize then (1 : ℤ) else 0) := by
        rw [whirVer_pub_netFlowInt_ne_pubIo cfg innerVk claim hop3Vk hop4aVk? tagMemInit (by decide)]
        have hI0 : [(0 : Goldilocks)] = [Goldilocks.ofNat v] ↔ v = 0 :=
          ⟨fun h => (gl_ofNat_inj_of_lt (a := 0) (by unfold Goldilocks.order; decide) hvOrd (List.cons.inj h).1).symm,
           fun h => by subst h; rfl⟩
        have hIM : [Goldilocks.ofNat cfg.memSize] = [Goldilocks.ofNat v] ↔ v = cfg.memSize :=
          ⟨fun h => (gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) hvOrd (List.cons.inj h).1).symm,
           fun h => by subst h; rfl⟩
        simp only [glNetFlowInt_cons, show glNetFlowInt [] tagMemInit [Goldilocks.ofNat v] = 0 from rfl,
          show tagFsmExec ≠ tagMemInit by decide, show tagRomChain ≠ tagMemInit by decide,
          false_and, true_and, ↓reduceIte,
          wv_glSignInt_one, wv_glSignInt_neg_one, add_zero, zero_add, hI0, hIM]
        by_cases h0' : v = 0 <;> by_cases hM' : v = cfg.memSize <;> simp [h0', hM'] <;> omega
      have hrow : ∀ g : Fin (2 ^ (m - 2)),
          glNetFlowInt (whirVerRowBusItems cfg.phaseTable W g) tagMemInit [Goldilocks.ofNat v] =
          if whirVerRowModeOf (W g) = .sMem then
            (if (W g 0 0).toNat + 1 = v then (1 : ℤ) else 0) - (if (W g 0 0).toNat = v then (1 : ℤ) else 0)
          else 0 := fun g => by
        have hother : ∀ {l : List GlBusItem}, (∀ it ∈ l, it.2.1 ≠ tagMemInit) →
            glNetFlowInt l tagMemInit [Goldilocks.ofNat v] = 0 := fun hne => wv_glNetFlowInt_eq_zero_of_all_ne_tag hne
        unfold whirVerRowBusItems; dsimp only
        cases hmd : whirVerRowModeOf (W g)
        · exact hother (fun _ hi => glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (whirVerTableBusItems_inTags _ _ _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (fsmMathABusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (fsmMerkleBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (fsmMathBBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (fsmChBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hi)
        · simp only [↓reduceIte]; unfold sMemBusItems glNetFlowInt
          simp only [List.filter_cons, List.filter_nil,
            show tagMem ≠ tagMemInit by decide, show tagXor ≠ tagMemInit by decide,
            false_and, decide_false, Bool.false_eq_true, ↓reduceIte, true_and]
          have haLt := (hFields g hmd).1
          have haEq : [W g 0 0] = [Goldilocks.ofNat v] ↔ (W g 0 0).toNat = v := by
            simp only [List.cons.injEq, and_true]
            exact ⟨fun h => by conv_lhs at h => rw [← gl_toNat_ofNat_self (W g 0 0)]
                               exact gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) hvOrd h,
                   fun h => by rw [← h, gl_toNat_ofNat_self]⟩
          have ha1Eq : [W g 0 0 + 1] = [Goldilocks.ofNat v] ↔ (W g 0 0).toNat + 1 = v := by
            have hadd : W g 0 0 + 1 = Goldilocks.ofNat ((W g 0 0).toNat + 1) := toZMod_injective (by
              rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, wv_gl_toZMod_eq_natCast_toNat]
              push_cast; rfl)
            rw [hadd]; simp only [List.cons.injEq, and_true]
            exact ⟨gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) hvOrd, fun h => h ▸ rfl⟩
          by_cases c1 : (W g 0 0).toNat = v <;> by_cases c2 : (W g 0 0).toNat + 1 = v <;>
            simp [haEq, ha1Eq, c1, c2, wv_glSignInt_one, wv_glSignInt_neg_one]
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (dPackBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (dChainBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (dPubBusItems_inTags _) (by decide) hi)
      have hsum : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.map fun g => glNetFlowInt (whirVerRowBusItems cfg.phaseTable W g) tagMemInit [Goldilocks.ofNat v]).sum =
          -edgeNetFlow ((l.filter fun g => decide (whirVerRowModeOf (W g) = .sMem)).map
            fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)) v := by
        intro l; induction l with
        | nil => simp [edgeNetFlow]
        | cons g tl ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, hrow g, ih]
          by_cases hm : whirVerRowModeOf (W g) = .sMem
          · simp only [hm, decide_true, ↓reduceIte, List.map_cons, edgeNetFlow, List.filter_cons]
            by_cases c1 : (W g 0 0).toNat = v <;> by_cases c2 : (W g 0 0).toNat + 1 = v <;>
              simp [c1, c2] <;> omega
          · simp [hm]
      rw [hsum, hpub] at h0; dsimp only [edges]; omega
    · have h0 : v ≠ 0 := by omega
      have hM : v ≠ cfg.memSize := by omega
      simp only [h0, hM, ↓reduceIte, sub_self]
      have hf1 : (edges.filter fun e => decide (e.1 = v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]
        rcases List.mem_map.mp he with ⟨g, hg, rfl⟩
        have := (hFields g (of_decide_eq_true (List.mem_filter.mp hg).2)).1; omega
      have hf2 : (edges.filter fun e => decide (e.2 = v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]
        rcases List.mem_map.mp he with ⟨g, hg, rfl⟩
        have := (hFields g (of_decide_eq_true (List.mem_filter.mp hg).2)).1; omega
      unfold edgeNetFlow; rw [hf1, hf2]; rfl
  have huniq := dag_flow_unique_chain (edges := edges) (N := cfg.memSize) hMemPos
    (fun e he => by rcases List.mem_map.mp he with ⟨_, _, rfl⟩; rfl)
    (by simpa [hMemPos.ne] using hFlow 0)
    (by simpa [hMemPos.ne'] using hFlow cfg.memSize)
    (fun x h1 h2 => by simpa [h1, h2] using hFlow x)
  intro a
  have hmapF : ∀ l : List (Fin (2 ^ (m - 2))),
      (((l.filter fun g => decide (whirVerRowModeOf (W g) = .sMem)).map fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)).filter
        fun e => decide (e.1 = a)).length =
      (l.filter fun g => decide (whirVerRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a)).length := by
    intro l; induction l with
    | nil => rfl
    | cons g tl ih =>
      simp only [List.filter_cons]
      by_cases hm : whirVerRowModeOf (W g) = .sMem
      · by_cases ha : (W g 0 0).toNat = a <;> simp [hm, ha, ih]
      · simp [hm, ih]
  rw [← hmapF]; exact huniq a

/-! ## 3. Per-Row Pre-Header, Zero-Assumption `u.st < cfg.phaseTable.size` & Base Chip Extraction -/

/-- Helper: one-hot extraction on `s_FsmMathA` (`7` opcodes `0..6`). -/
private theorem fsmMathA_oh_oneHot {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    (hmd : whirVerRowModeOf (W g) = .sFsmMathA) :
    let oh : Fin 7 → Goldilocks := fun k =>
      match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17 | 4 => W g 2 18 | 5 => W g 2 19 | _ => W g 1 2
    ∃ k0 : Fin 7, oh k0 = 1 ∧ (∀ j : Fin 7, j ≠ k0 → oh j = 0) ∧
      W g 1 17 = Goldilocks.ofNat k0.val := by
  have hma := (C.mode_iff g).2.2.2.2.2.2.2.2.2.1.mpr hmd
  let oh : Fin 7 → Goldilocks := fun k =>
    match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17 | 4 => W g 2 18 | 5 => W g 2 19 | _ => W g 1 2
  have hbo : ∀ k : Fin 7, oh k = 0 ∨ oh k = 1 := fun k => by
    have hr : selFsmMathA (W g) * oh k * (oh k - 1) = Goldilocks.zero :=
      C.hFsmMathARes g _ (by
        unfold fsmMathAResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hma (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hs0 : oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6 = 1 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hma (C.hFsmMathARes g _ (by
      unfold fsmMathAResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ List.mem_cons_self))))))
  obtain ⟨k0, hk1, hk0⟩ := gl_oneHot_unique (by decide) oh hbo (by rw [wv_gl_sum_fin7_eq]; exact hs0)
  have hopEq : W g 1 17 = oh 1 + fieldOfNat 2 * oh 2 + fieldOfNat 3 * oh 3 +
      fieldOfNat 4 * oh 4 + fieldOfNat 5 * oh 5 + fieldOfNat 6 * oh 6 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hma (C.hFsmMathARes g _ (by
      unfold fsmMathAResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hev : ∀ k : Fin 7, oh k = if k = k0 then 1 else 0 := fun k => by
    by_cases h : k = k0
    · subst h; simp [hk1]
    · simp [h, hk0 k h]
  refine ⟨k0, hk1, hk0, ?_⟩
  rw [hopEq, hev 1, hev 2, hev 3, hev 4, hev 5, hev 6]
  fin_cases k0 <;> decide

/-- Helper: one-hot extraction on `s_FsmMathB` (`7` slots covering opcodes `7..11`). -/
private theorem fsmMathB_oh_oneHot {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    (hmd : whirVerRowModeOf (W g) = .sFsmMathB) :
    let oh : Fin 7 → Goldilocks := fun k =>
      match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17 | 4 => W g 2 18 | 5 => W g 1 2 | _ => W g 1 9
    ∃ k0 : Fin 7, oh k0 = 1 ∧ (∀ j : Fin 7, j ≠ k0 → oh j = 0) ∧
      W g 1 17 = Goldilocks.ofNat (match k0.val with
        | 0 | 1 => 7 | 2 => 8 | 3 => 9 | 4 => 10 | _ => 11) := by
  have hmb := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
  let oh : Fin 7 → Goldilocks := fun k =>
    match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17 | 4 => W g 2 18 | 5 => W g 1 2 | _ => W g 1 9
  have hbo : ∀ k : Fin 7, oh k = 0 ∨ oh k = 1 := fun k => by
    have hr : selFsmMathB (W g) * oh k * (oh k - 1) = Goldilocks.zero :=
      C.hFsmMathBRes g _ (by
        unfold fsmMathBResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hmb (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hs0 : oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6 = 1 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hmb (C.hFsmMathBRes g _ (by
      unfold fsmMathBResiduals; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))))
  obtain ⟨k0, hk1, hk0⟩ := gl_oneHot_unique (by decide) oh hbo (by rw [wv_gl_sum_fin7_eq]; exact hs0)
  have hopEq : W g 1 17 = fieldOfNat opMHorner * (oh 0 + oh 1) + fieldOfNat opMFoldPair * oh 2 +
      fieldOfNat opMPwTerm * oh 3 + fieldOfNat opMYSq * oh 4 + fieldOfNat opMBrEq * (oh 5 + oh 6) :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hmb (C.hFsmMathBRes g _ (by
      unfold fsmMathBResiduals
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hev : ∀ k : Fin 7, oh k = if k = k0 then 1 else 0 := fun k => by
    by_cases h : k = k0
    · subst h; simp [hk1]
    · simp [h, hk0 k h]
  refine ⟨k0, hk1, hk0, ?_⟩
  rw [hopEq, hev 0, hev 1, hev 2, hev 3, hev 4, hev 5, hev 6]
  fin_cases k0 <;> decide

/-- Helper: one-hot extraction on `s_FsmMerkle` (`7` opcodes `12..18`). -/
private theorem fsmMerkle_oh_oneHot {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    (hmd : whirVerRowModeOf (W g) = .sFsmMerkle) :
    let oh : Fin 7 → Goldilocks := fun k =>
      match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17 | 4 => W g 2 18 | 5 => W g 1 2 | _ => W g 1 9
    ∃ k0 : Fin 7, oh k0 = 1 ∧ (∀ j : Fin 7, j ≠ k0 → oh j = 0) ∧
      W g 1 17 = Goldilocks.ofNat (12 + k0.val) := by
  have hmk := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.1.mpr hmd
  let oh : Fin 7 → Goldilocks := fun k =>
    match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17 | 4 => W g 2 18 | 5 => W g 1 2 | _ => W g 1 9
  have hbo : ∀ k : Fin 7, oh k = 0 ∨ oh k = 1 := fun k => by
    have hr : selFsmMerkle (W g) * oh k * (oh k - 1) = Goldilocks.zero :=
      C.hFsmMerkleRes g _ (by
        unfold fsmMerkleResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hmk (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  have hs0 : oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6 = 1 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hmk (C.hFsmMerkleRes g _ (by
      unfold fsmMerkleResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))))
  obtain ⟨k0, hk1, hk0⟩ := gl_oneHot_unique (by decide) oh hbo (by rw [wv_gl_sum_fin7_eq]; exact hs0)
  have hopEq : W g 1 17 = fieldOfNat opMrkLeafR0Even * oh 0 + fieldOfNat opMrkLeafR0Odd * oh 1 +
      fieldOfNat opMrkAssertE0 * oh 2 + fieldOfNat opMMulMem * oh 3 +
      fieldOfNat opMrkInv * oh 4 + fieldOfNat opFsmHaltAccept * oh 5 + fieldOfNat opFsmRetA0 * oh 6 :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hmk (C.hFsmMerkleRes g _ (by
      unfold fsmMerkleResiduals
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hev : ∀ k : Fin 7, oh k = if k = k0 then 1 else 0 := fun k => by
    by_cases h : k = k0
    · subst h; simp [hk1]
    · simp [h, hk0 k h]
  refine ⟨k0, hk1, hk0, ?_⟩
  rw [hopEq, hev 0, hev 1, hev 2, hev 3, hev 4, hev 5, hev 6]
  fin_cases k0 <;> decide

/-- Helper: exact `op = 19 + k0.val` on `s_FsmCh` (`20` opcodes `19..38`). -/
private theorem fsmCh_oh_op_eq {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    (hmd : whirVerRowModeOf (W g) = .sFsmCh) :
    ∃ k0 : Fin 20, fsmChOh (W g) k0 = 1 ∧ (∀ j : Fin 20, j ≠ k0 → fsmChOh (W g) j = 0) ∧
      W g 1 17 = Goldilocks.ofNat (opChPubIo + k0.val) := by
  obtain ⟨_, k0, hk1, hk0⟩ := C.fsmChOh_oneHot hmd
  have hch := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
  have hopEq : W g 1 17 = (List.finRange 20).foldl
      (fun acc k => acc + fieldOfNat (opChPubIo + k.val) * fsmChOh (W g) k) (0 : Goldilocks) :=
    gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hch (C.hFsmChRes g _ (by
      unfold fsmChResiduals; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hfold : ∀ (xs : List (Fin 20)) (acc : Goldilocks),
      xs.Nodup →
      xs.foldl (fun a k => a + fieldOfNat (opChPubIo + k.val) * fsmChOh (W g) k) acc =
      if k0 ∈ xs then acc + Goldilocks.ofNat (opChPubIo + k0.val) else acc := by
    intro xs; induction xs with
    | nil => intro acc _; simp
    | cons a tl ih =>
      intro acc hnd
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      rw [List.foldl_cons, ih _ hnd']
      by_cases ha : a = k0
      · subst ha; rw [hk1]; simp only [List.mem_cons, true_or, ↓reduceIte, hnot]
        apply toZMod_injective
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, mul_one,
            toZMod_fieldOfNat, Goldilocks.toZMod_add, toZMod_ofNat]
      · rw [hk0 a ha]
        have hzero : acc + fieldOfNat (opChPubIo + a.val) * (0 : Goldilocks) = acc := toZMod_injective (by
          rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, mul_zero, add_zero])
        rw [hzero]; simp only [List.mem_cons, Ne.symm ha, false_or]
  refine ⟨k0, hk1, hk0, ?_⟩
  rw [hopEq, hfold (List.finRange 20) 0 (List.nodup_finRange 20)]
  simp only [List.mem_finRange, ↓reduceIte]
  apply toZMod_injective; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]

/-- Helper: `selFsm` and `selFmaRow` evaluate to `1` on the respective FSM row modes. -/
private theorem whirVer_selFsm_eq_one {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))} :
    let w := W g
    let sMa := selWhirVerSub w ⟨0, by decide⟩
    let sMk := selWhirVerSub w ⟨1, by decide⟩
    let sMb := selWhirVerSub w ⟨2, by decide⟩
    let sCh := selWhirVerSub w ⟨3, by decide⟩
    ((whirVerRowModeOf w = .sFsmMathA ∨ whirVerRowModeOf w = .sFsmMerkle ∨
      whirVerRowModeOf w = .sFsmMathB ∨ whirVerRowModeOf w = .sFsmCh) →
      selT w * (sMa + sMk + sMb + sCh) = 1) ∧
    ((whirVerRowModeOf w = .sFsmMathA ∨ whirVerRowModeOf w = .sFsmMerkle ∨
      whirVerRowModeOf w = .sFsmMathB) →
      selT w * (sMa + sMk + sMb) = 1) := by
  intro w sMa sMk sMb sCh
  have hm := C.mode_iff g
  have h01 : ∀ (k : WhirVerRowMode) (x : Goldilocks), (x = 1 ↔ whirVerRowModeOf w = k) →
      (x = 0 ∨ x = 1) → whirVerRowModeOf w ≠ k → x = 0 := fun k x hiff hbo hne => by
    rcases hbo with h0 | h1; exact h0; exact absurd (hiff.mp h1) hne
  have hboOf : ∀ (j : Fin 14), selT w * selWhirVerSub w j = 0 ∨ selT w * selWhirVerSub w j = 1 := fun j => by
    have hoh := whirVerSelector_oneHot w (C.hGlobRes g) (C.hSubRes g)
    dsimp only at hoh
    let wE := mapMacroRow GoldilocksExt5.embed w
    let sels : List GoldilocksExt5 :=
      [selG wE, selBInit wE, selBFin wE, selE wE,
       (selT wE).mul (selWhirVerLut wE),
       (selT wE).mul (selWhirVerSub wE ⟨0, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨1, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨2, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨3, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨4, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨5, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨6, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨7, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨8, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨9, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨10, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨11, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨12, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨13, by decide⟩)]
    have hlen : sels.length = 19 := rfl
    have hlt : 5 + j.val < sels.length := by rw [hlen]; omega
    have hidx : sels[5 + j.val]'hlt = (selT wE).mul (selWhirVerSub wE j) := by fin_cases j <;> rfl
    have hprod : ((selT wE).mul (selWhirVerSub wE j)).toModel = glM (selT w * selWhirVerSub w j) := by
      rw [ext5_toModel_mul,
          show (selT wE).toModel = glM (selT w) from by
            change ext5ToModelHom.toFun _ = glToModelHom.toFun _
            rw [ext5ToModelHom.map_selT, glToModelHom.map_selT, mapMacroRow_embed_toModel],
          show selWhirVerSub wE j = GoldilocksExt5.embed (selWhirVerSub w j) from rfl,
          ext5_toModel_embed_gl, ← glM_mul]
    by_cases he : 5 + j.val = (whirVerRowModeOf w).idx
    · right
      have hget : (sels[5 + j.val]'hlt).toModel = 1 := by simpa [sels, wE, he] using hoh.1
      rw [hidx, hprod] at hget
      exact glM_injective (hget.trans glM_one'.symm)
    · left
      have h0 : (sels[5 + j.val]'hlt).toModel = 0 := hoh.2 (5 + j.val) hlt he
      rw [hidx, hprod] at h0
      exact glM_injective (h0.trans glM_zero'.symm)
  have hMa0 : whirVerRowModeOf w ≠ .sFsmMathA → selFsmMathA w = 0 := h01 .sFsmMathA _ hm.2.2.2.2.2.2.2.2.2.1 (hboOf 0)
  have hMk0 : whirVerRowModeOf w ≠ .sFsmMerkle → selFsmMerkle w = 0 := h01 .sFsmMerkle _ hm.2.2.2.2.2.2.2.2.2.2.1 (hboOf 1)
  have hMb0 : whirVerRowModeOf w ≠ .sFsmMathB → selFsmMathB w = 0 := h01 .sFsmMathB _ hm.2.2.2.2.2.2.2.2.2.2.2.1 (hboOf 2)
  have hCh0 : whirVerRowModeOf w ≠ .sFsmCh → selFsmCh w = 0 := h01 .sFsmCh _ hm.2.2.2.2.2.2.2.2.2.2.2.2.1 (hboOf 3)
  have hDist4 : selT w * (sMa + sMk + sMb + sCh) = selFsmMathA w + selFsmMerkle w + selFsmMathB w + selFsmCh w :=
    toZMod_injective (by unfold selFsmMathA selFsmMerkle selFsmMathB selFsmCh; simp [sMa, sMk, sMb, sCh, Goldilocks.toZMod_add, Goldilocks.toZMod_mul]; ring)
  have hDist3 : selT w * (sMa + sMk + sMb) = selFsmMathA w + selFsmMerkle w + selFsmMathB w :=
    toZMod_injective (by unfold selFsmMathA selFsmMerkle selFsmMathB; simp [sMa, sMk, sMb, Goldilocks.toZMod_add, Goldilocks.toZMod_mul]; ring)
  constructor
  · intro h
    rw [hDist4]
    rcases h with h | h | h | h
    · rw [hm.2.2.2.2.2.2.2.2.2.1.mpr h, hMk0 (by rw [h]; decide), hMb0 (by rw [h]; decide), hCh0 (by rw [h]; decide)]; decide
    · rw [hMa0 (by rw [h]; decide), hm.2.2.2.2.2.2.2.2.2.2.1.mpr h, hMb0 (by rw [h]; decide), hCh0 (by rw [h]; decide)]; decide
    · rw [hMa0 (by rw [h]; decide), hMk0 (by rw [h]; decide), hm.2.2.2.2.2.2.2.2.2.2.2.1.mpr h, hCh0 (by rw [h]; decide)]; decide
    · rw [hMa0 (by rw [h]; decide), hMk0 (by rw [h]; decide), hMb0 (by rw [h]; decide), hm.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr h]; decide
  · intro h
    rw [hDist3]
    rcases h with h | h | h
    · rw [hm.2.2.2.2.2.2.2.2.2.1.mpr h, hMk0 (by rw [h]; decide), hMb0 (by rw [h]; decide)]; decide
    · rw [hMa0 (by rw [h]; decide), hm.2.2.2.2.2.2.2.2.2.2.1.mpr h, hMb0 (by rw [h]; decide)]; decide
    · rw [hMa0 (by rw [h]; decide), hMk0 (by rw [h]; decide), hm.2.2.2.2.2.2.2.2.2.2.2.1.mpr h]; decide

private theorem whirVerRowMode_idx_inj {a b : WhirVerRowMode} (h : a.idx = b.idx) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Helper: per-chip selector zeroing on any FSM row (`mode ≠ k → sel_k = 0`). -/
theorem whirVer_fsmSel_zero_of_ne {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))} :
    (whirVerRowModeOf (W g) ≠ .sFsmMathA → selFsmMathA (W g) = 0) ∧
    (whirVerRowModeOf (W g) ≠ .sFsmMerkle → selFsmMerkle (W g) = 0) ∧
    (whirVerRowModeOf (W g) ≠ .sFsmMathB → selFsmMathB (W g) = 0) ∧
    (whirVerRowModeOf (W g) ≠ .sFsmCh → selFsmCh (W g) = 0) := by
  have hoh := whirVerSelector_oneHot (W g) (C.hGlobRes g) (C.hSubRes g)
  dsimp only at hoh
  have hZ : ∀ (j : Fin 14) (k : WhirVerRowMode), k.idx = 5 + j.val →
      whirVerRowModeOf (W g) ≠ k → selT (W g) * selWhirVerSub (W g) j = 0 := fun j k hk hne => by
    have hidxNe : 5 + j.val ≠ (whirVerRowModeOf (W g)).idx := fun heq =>
      hne (whirVerRowMode_idx_inj (heq.symm.trans hk.symm))
    let wE := mapMacroRow GoldilocksExt5.embed (W g)
    let sels : List GoldilocksExt5 :=
      [selG wE, selBInit wE, selBFin wE, selE wE,
       (selT wE).mul (selWhirVerLut wE),
       (selT wE).mul (selWhirVerSub wE ⟨0, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨1, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨2, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨3, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨4, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨5, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨6, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨7, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨8, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨9, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨10, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨11, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨12, by decide⟩),
       (selT wE).mul (selWhirVerSub wE ⟨13, by decide⟩)]
    have hlen : sels.length = 19 := rfl
    have hlt : 5 + j.val < sels.length := by rw [hlen]; omega
    have h0 : (sels[5 + j.val]'hlt).toModel = 0 := hoh.2 (5 + j.val) hlt hidxNe
    have hget : sels[5 + j.val]'hlt = (selT wE).mul (selWhirVerSub wE j) := by fin_cases j <;> rfl
    rw [hget, ext5_toModel_mul,
        show (selT wE).toModel = glM (selT (W g)) from by
          change ext5ToModelHom.toFun _ = glToModelHom.toFun _
          rw [ext5ToModelHom.map_selT, glToModelHom.map_selT, mapMacroRow_embed_toModel],
        show selWhirVerSub wE j = GoldilocksExt5.embed (selWhirVerSub (W g) j) from rfl,
        ext5_toModel_embed_gl, ← glM_mul] at h0
    exact glM_injective (h0.trans glM_zero'.symm)
  exact ⟨hZ 0 .sFsmMathA rfl, hZ 1 .sFsmMerkle rfl, hZ 2 .sFsmMathB rfl, hZ 3 .sFsmCh rfl⟩

/-- Pre-header invariants valid on EVERY FSM row BEFORE knowing `u.st < cfg.phaseTable.size`:
`u.step < 2^24`, `u.st < phaseLutSize`, `u ≠ halt`, `TAG_PHASE_CFG` binding, exact step
progression `v = halt ∨ v.step = u.step + 1`, and padding-entry behavior (`op = 0 → v.st = nxt`). -/
theorem whirVer_fsmRow_pre_header {m : ℕ} {phaseTable : Array PhaseEntry}
    {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks} {pubEntries : Array SignedPubEntry}
    (C : WhirVerAirBusCtx m phaseTable W pubEntries) {g : Fin (2 ^ (m - 2))}
    {u v : FsmExecVertex} {w : MacroRow Goldilocks}
    (he : whirVerFsmEdge W g = some (u, v, w)) :
    w = W g ∧
    u.step < 2 ^ 24 ∧
    u.st < phaseLutSize ∧
    u ≠ FsmExecVertex.halt ∧
    (W g 1 1, W g 1 17, W g 1 18, W g 1 19, W g 3 0, W g 3 1) = phaseProgEntryAt u.st phaseTable ∧
    (v = FsmExecVertex.halt ∨ v.step = u.step + 1) ∧
    (W g 1 17 = 0 → whirVerRowModeOf (W g) = .sFsmMathA ∧ v.st = (W g 3 1).toNat) := by
  have hwEq : w = W g := (whirVerFsmEdge_lt he).2.2
  have hmd4 : whirVerRowModeOf (W g) = .sFsmMathA ∨ whirVerRowModeOf (W g) = .sFsmMerkle ∨
      whirVerRowModeOf (W g) = .sFsmMathB ∨ whirVerRowModeOf (W g) = .sFsmCh := by
    have h := whirVerFsmEdge_some_iff (W := W) (g := g)
    rw [he] at h; rcases h.mp rfl with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inr h4))
  have hHdrMem : ∀ it ∈ fsmHeaderBusItems (W g) (fsmEn (whirVerRowModeOf (W g)) (W g))
      (fsmYn (whirVerRowModeOf (W g)) (W g)), it ∈ whirVerTraceBusItems phaseTable W := fun it hit => by
    refine List.mem_flatMap.mpr ⟨g, List.mem_finRange g, ?_⟩
    unfold whirVerRowBusItems; dsimp only
    rcases hmd4 with h | h | h | h <;> rw [h] at hit ⊢ <;> exact List.mem_append_left _ hit
  have hUstep : u.step = (W g 1 0).toNat := by
    unfold whirVerFsmEdge at he; dsimp only at he
    rcases hmd4 with h | h | h | h <;> (rw [h] at he; cases Option.some.inj he; rfl)
  have hUst : u.st = (W g 1 1).toNat := by
    unfold whirVerFsmEdge at he; dsimp only at he
    rcases hmd4 with h | h | h | h <;> (rw [h] at he; cases Option.some.inj he; rfl)
  have hVstep : v.step = (W g 1 7).toNat := by
    unfold whirVerFsmEdge at he; dsimp only at he
    rcases hmd4 with h | h | h | h <;> (rw [h] at he; cases Option.some.inj he; rfl)
  have hVst : v.st = (W g 1 8).toNat := by
    unfold whirVerFsmEdge at he; dsimp only at he
    rcases hmd4 with h | h | h | h <;> (rw [h] at he; cases Option.some.inj he; rfl)
  -- `u.step < 2^24` via `whirVerFsmSharedResiduals` (`stepDecomp`) + 3 `TAG_XOR` bytes.
  have hStepLt : u.step < 2 ^ 24 := by
    have hsel1 := (whirVer_selFsm_eq_one C).1 hmd4
    have hr := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hsel1 (C.hFsmSharedRes g _ (by
      unfold whirVerFsmSharedResiduals; exact List.mem_cons_self)))
    have hb14 := (C.hXorSound (a := W g 1 14) (b := 0) (c := W g 1 14) (hHdrMem _ (by unfold fsmHeaderBusItems; simp))).1
    have hb15 := (C.hXorSound (a := W g 1 15) (b := 0) (c := W g 1 15) (hHdrMem _ (by unfold fsmHeaderBusItems; simp))).1
    have hb16 := (C.hXorSound (a := W g 1 16) (b := 0) (c := W g 1 16) (hHdrMem _ (by unfold fsmHeaderBusItems; simp))).1
    have hEq : W g 1 0 = Goldilocks.ofNat ((W g 1 14).toNat + 256 * (W g 1 15).toNat + 65536 * (W g 1 16).toNat) :=
      hr.trans (toZMod_injective (by
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
            toZMod_fieldOfNat, toZMod_fieldOfNat, toZMod_ofNat,
            wv_gl_toZMod_eq_natCast_toNat, wv_gl_toZMod_eq_natCast_toNat, wv_gl_toZMod_eq_natCast_toNat]
        push_cast; rfl))
    rw [hUstep, hEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]; omega
  -- `TAG_PHASE_CFG` binding + `u.st < phaseLutSize < fsmHaltSentinel`.
  have hPh := C.hPhaseCfgSound (st := W g 1 1) (op := W g 1 17) (p0 := W g 1 18) (p1 := W g 1 19)
    (p2 := W g 3 0) (nxt := W g 3 1) (hHdrMem _ (by unfold fsmHeaderBusItems; simp))
  have hStLt : u.st < phaseLutSize := by rw [hUst]; exact hPh.1
  have hNotHalt : u ≠ FsmExecVertex.halt := fun h => by
    have := congrArg FsmExecVertex.st h
    dsimp [FsmExecVertex.halt] at this; unfold fsmHaltSentinel pcHaltSentinel phaseLutSize at *; omega
  have hStep1Nat : (W g 1 0 + 1).toNat = u.step + 1 := by
    have hEq : W g 1 0 + 1 = Goldilocks.ofNat (u.step + 1) := toZMod_injective (by
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, wv_gl_toZMod_eq_natCast_toNat, ← hUstep]
      push_cast; rfl)
    rw [hEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  refine ⟨hwEq, hStepLt, hStLt, hNotHalt, hUst ▸ hPh.2, ?_, ?_⟩
  · rcases hmd4 with hmd | hmd | hmd | hmd
    · -- `.sFsmMathA`
      right
      have hma := (C.mode_iff g).2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hsn := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hma (C.hFsmMathARes g _ (by
        unfold fsmMathAResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
      rw [hVstep, hsn, hStep1Nat]
    · -- `.sFsmMerkle`
      have hmk := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      obtain ⟨k0, hk1, hk0, _⟩ := fsmMerkle_oh_oneHot C hmd
      by_cases h5 : k0 = ⟨5, by decide⟩
      · -- `oh 5 = W g 1 2 = 1`: halt transition (`v = FsmExecVertex.halt`)!
        left
        have hmkH : W g 1 2 = 1 := by simpa [h5] using hk1
        have h0 : W g 2 14 = 0 := hk0 0 (by rw [h5]; decide)
        have h1 : W g 2 15 = 0 := hk0 1 (by rw [h5]; decide)
        have h2 : W g 2 16 = 0 := hk0 2 (by rw [h5]; decide)
        have h3 : W g 2 17 = 0 := hk0 3 (by rw [h5]; decide)
        have h4 : W g 2 18 = 0 := hk0 4 (by rw [h5]; decide)
        have h6 : W g 1 9 = 0 := hk0 6 (by rw [h5]; decide)
        have hHaltR : ∀ r ∈ [selFsmMerkle (W g) * W g 1 2 * (W g 1 5 - 1),
            selFsmMerkle (W g) * W g 1 2 * W g 1 7,
            selFsmMerkle (W g) * W g 1 2 * (W g 1 8 - fieldOfNat fsmHaltSentinel),
            selFsmMerkle (W g) * W g 1 2 * W g 1 10,
            selFsmMerkle (W g) * W g 1 2 * W g 1 11,
            selFsmMerkle (W g) * W g 1 2 * W g 1 12,
            selFsmMerkle (W g) * W g 1 2 * W g 1 13], r = Goldilocks.zero := fun r hr =>
          C.hFsmMerkleRes g r (by unfold fsmMerkleResiduals; exact List.mem_append_right _ hr)
        have h11 : selFsmMerkle (W g) * W g 1 2 = 1 := by rw [hmk, hmkH]; decide
        have hsN0 : W g 1 7 = 0 := gl_mul_eq_zero_of_one h11 (hHaltR _ (by simp))
        have hstN : W g 1 8 = fieldOfNat fsmHaltSentinel := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h11 (hHaltR _ (by simp)))
        have hiN0 : W g 1 10 = 0 := gl_mul_eq_zero_of_one h11 (hHaltR _ (by simp))
        have hjN0 : W g 1 11 = 0 := gl_mul_eq_zero_of_one h11 (hHaltR _ (by simp))
        have ha0N0 : W g 1 12 = 0 := gl_mul_eq_zero_of_one h11 (hHaltR _ (by simp))
        have ha1N0 : W g 1 13 = 0 := gl_mul_eq_zero_of_one h11 (hHaltR _ (by simp))
        have hstNN : (W g 1 8).toNat = fsmHaltSentinel := by
          rw [hstN, show (fieldOfNat fsmHaltSentinel : Goldilocks) = Goldilocks.ofNat fsmHaltSentinel from
            toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat]),
            gl_ofNat_toNat_eq_of_lt (by unfold fsmHaltSentinel pcHaltSentinel Goldilocks.order; omega)]
        have hen0 : ∀ k : Fin 5, fsmEn .sFsmMerkle (W g) k = 0 := fun k => by
          unfold fsmEn; dsimp only; rw [h0, h1, h2, h3, h4, h6]
          apply toZMod_injective; cases hk : (k.val == 0) <;>
            simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero]
        have hyn0 : ∀ k : Fin 5, fsmYn .sFsmMerkle (W g) k = 0 := fun k => by
          unfold fsmYn; dsimp only; rw [hmkH]
          apply toZMod_injective; simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero]
        unfold whirVerFsmEdge at he; dsimp only at he; rw [hmd] at he
        cases Option.some.inj he
        unfold FsmExecVertex.halt GoldilocksExt5.zero
        simp only [hsN0, hstNN, hiN0, hjN0, ha0N0, ha1N0, hen0, hyn0]
        rfl
      · -- `oh 5 = W g 1 2 = 0`: non-halt transition (`stepN = step + 1`)!
        right
        have hmkH0 : W g 1 2 = 0 := hk0 5 (Ne.symm h5)
        have hnh : selFsmMerkle (W g) * ((1 : Goldilocks) - W g 1 2) = 1 := by rw [hmk, hmkH0]; decide
        have hsn := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hnh (C.hFsmMerkleRes g _ (by
          unfold fsmMerkleResiduals
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
        rw [hVstep, hsn, hStep1Nat]
    · -- `.sFsmMathB`
      right
      have hmb := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hsn := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hmb (C.hFsmMathBRes g _ (by
        unfold fsmMathBResiduals
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      rw [hVstep, hsn, hStep1Nat]
    · -- `.sFsmCh`
      right
      have hch := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hsn := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hch (C.hFsmChRes g _ (by
        unfold fsmChResiduals
        exact List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      rw [hVstep, hsn, hStep1Nat]
  · intro hop0
    rcases hmd4 with hmd | hmd | hmd | hmd
    · have hma := (C.mode_iff g).2.2.2.2.2.2.2.2.2.1.mpr hmd
      have hstN := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hma (C.hFsmMathARes g _ (by
        unfold fsmMathAResiduals
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
      exact ⟨hmd, by rw [hVst, hstN]⟩
    · exfalso; obtain ⟨k0, _, _, hopEq⟩ := fsmMerkle_oh_oneHot C hmd
      rw [hop0] at hopEq; fin_cases k0 <;> exact absurd hopEq (by decide)
    · exfalso; obtain ⟨k0, _, _, hopEq⟩ := fsmMathB_oh_oneHot C hmd
      rw [hop0] at hopEq; fin_cases k0 <;> exact absurd hopEq (by decide)
    · exfalso; obtain ⟨k0, _, _, hopEq⟩ := fsmCh_oh_op_eq C hmd
      rw [hop0] at hopEq; fin_cases k0 <;> exact absurd hopEq (by decide)

/-- **Zero-Assumption Proof of `u.st < cfg.phaseTable.size` on EVERY `WhirVerAir` FSM Row:**
Combines `dag_flow_zero_ghost_exec` with `phaseProgEntryAt` padding monotonicity (`op = 0, nxt = st + 1`):
any FSM row entering the padding region (`st ≥ phaseTable.size`) is trapped forever incrementing `st`
by `+1` and can never reach `FsmExecVertex.halt` (`st = 65535 > 2048`), contradicting the unique
`init → halt` execution path! -/
theorem whirVer_fsm_st_lt_size {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hValid : cfg.isValid = true) :
    ∀ g e, whirVerFsmEdge W g = some e → e.1.st < cfg.phaseTable.size := by
  have htblLe := (whirVerConfig_isValid_unpack hValid).2.2.2.2.2.2
  have hFlow := whirVer_fsmExec_flow_sound C
  let fsmRows := (List.finRange (2 ^ (m - 2))).filterMap (whirVerFsmEdge W)
  let edges := fsmRows.map fun e => (e.1, e.2.1)
  have hEdgeValid : ∀ e ∈ edges, e.1 ≠ FsmExecVertex.halt ∧ (e.2 = FsmExecVertex.halt ∨ e.2.step = e.1.step + 1) := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hm, rfl⟩
    rcases List.mem_filterMap.mp hm with ⟨g, _, hge⟩
    have hp := whirVer_fsmRow_pre_header C hge
    exact ⟨hp.2.2.2.1, hp.2.2.2.2.2.1⟩
  have hneIH : FsmExecVertex.init ≠ FsmExecVertex.halt := by
    intro h; have := congrArg FsmExecVertex.st h
    dsimp [FsmExecVertex.init, FsmExecVertex.halt, fsmHaltSentinel, pcHaltSentinel] at this; omega
  obtain ⟨path, h2, hP0, hPLast, hPStep, hPerm⟩ := dag_flow_zero_ghost_exec
    FsmExecVertex.step FsmExecVertex.init FsmExecVertex.halt hneIH rfl edges
    (fun e he => hEdgeValid e he) hFlow.1 hFlow.2.1 hFlow.2.2
  have hPathEdge : ∀ (k : ℕ) (hk : k + 1 < path.length),
      ∃ g w, whirVerFsmEdge W g = some (path[k]'(by omega), path[k + 1]'hk, w) := by
    intro k hk
    have hmem : (path[k]'(by omega), path[k + 1]'hk) ∈ edges :=
      hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, rfl⟩)
    rcases List.mem_map.mp hmem with ⟨⟨u, v, w⟩, hm, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases List.mem_filterMap.mp hm with ⟨g, _, hge⟩
    exact ⟨g, w, hge⟩
  have hTrap : ∀ (k : ℕ) (hk : k < path.length),
      cfg.phaseTable.size ≤ (path[k]'hk).st → (path[k]'hk).st < phaseLutSize →
      ∀ (j : ℕ) (hj : k + j < path.length),
        cfg.phaseTable.size ≤ (path[k + j]'hj).st ∧ (path[k + j]'hj).st < phaseLutSize + 1 := by
    intro k hk hge hlt j
    induction j with
    | zero => intro hj; simp only [Nat.add_zero]; exact ⟨hge, by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨hgeJ, hltJ⟩ := ih (by omega)
      obtain ⟨g, w, hgeE⟩ := hPathEdge (k + j) (by omega)
      have hp := whirVer_fsmRow_pre_header C hgeE
      have hStLt : (path[k + j]'(by omega)).st < phaseLutSize := hp.2.2.1
      have hPh := hp.2.2.2.2.1
      unfold phaseProgEntryAt at hPh
      rw [Nat.mod_eq_of_lt hStLt] at hPh
      have hNotLt : ¬ (path[k + j]'(by omega)).st < min cfg.phaseTable.size phaseLutSize :=
        Nat.not_lt.mpr (le_trans (Nat.min_le_left _ _) hgeJ)
      simp only [hNotLt, ↓reduceIte, Prod.mk.injEq] at hPh
      have hOp0 : W g 1 17 = 0 := hPh.2.1
      have hNxtEq : W g 3 1 = Goldilocks.ofNat ((path[k + j]'(by omega)).st + 1) := hPh.2.2.2.2.2
      have hvSt := (hp.2.2.2.2.2.2 hOp0).2
      rw [hNxtEq, gl_ofNat_toNat_eq_of_lt (by unfold phaseLutSize Goldilocks.order at *; omega)] at hvSt
      change cfg.phaseTable.size ≤ (path[k + j + 1]'hj).st ∧ (path[k + j + 1]'hj).st < phaseLutSize + 1
      rw [hvSt]; omega
  intro g e hge
  have hmem : (e.1, e.2.1) ∈ edges :=
    List.mem_map.mpr ⟨e, List.mem_filterMap.mpr ⟨g, List.mem_finRange g, hge⟩, rfl⟩
  rcases List.mem_map.mp (hPerm.mem_iff.mp hmem) with ⟨k, _, heq⟩
  have he1 : e.1 = path[k.val]'(by omega) := (Prod.mk.inj heq).1.symm
  rw [he1]
  by_contra hnot
  have hgeK : cfg.phaseTable.size ≤ (path[k.val]'(by omega)).st := by omega
  have hltK : (path[k.val]'(by omega)).st < phaseLutSize := he1 ▸ (whirVer_fsmRow_pre_header C hge).2.2.1
  have hEnd := hTrap k.val (by omega) hgeK hltK (path.length - 1 - k.val) (by omega)
  have hEqLast : path[k.val + (path.length - 1 - k.val)]'(by omega) = FsmExecVertex.halt := by
    have hi : k.val + (path.length - 1 - k.val) = path.length - 1 := by omega
    simp only [hi]; exact hPLast
  rw [hEqLast] at hEnd
  dsimp [FsmExecVertex.halt] at hEnd
  unfold fsmHaltSentinel pcHaltSentinel phaseLutSize at hEnd; omega

/-- Complete `WhirVerRowHeader` extraction on ANY FSM row `g`! -/
theorem whirVer_fsmRow_header_sound {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hValid : cfg.isValid = true) (hPhWf : phaseTableWellFormed cfg.phaseTable)
    {g : Fin (2 ^ (m - 2))} {u v : FsmExecVertex} {w : MacroRow Goldilocks}
    (he : whirVerFsmEdge W g = some (u, v, w)) :
    WhirVerRowHeader cfg u v w := by
  have hp := whirVer_fsmRow_pre_header C he
  have hstLt : u.st < cfg.phaseTable.size := whirVer_fsm_st_lt_size C hValid g (u, v, w) he
  have htblLe := (whirVerConfig_isValid_unpack hValid).2.2.2.2.2.2
  have hPh := hp.2.2.2.2.1
  unfold phaseProgEntryAt at hPh
  rw [Nat.mod_eq_of_lt hp.2.2.1] at hPh
  have hMin : u.st < min cfg.phaseTable.size phaseLutSize := by omega
  simp only [hMin, ↓reduceIte, Prod.mk.injEq] at hPh
  have hGetD : cfg.phaseTable.getD u.st default = cfg.phaseTable[u.st]! := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hstLt, Option.getD_some, getElem!_pos]
  rw [hGetD] at hPh
  have hwf := hPhWf.2 u.st hstLt
  have hPos : cfg.phaseTable[u.st]! = cfg.phaseTable[u.st]'hstLt := getElem!_pos cfg.phaseTable u.st hstLt
  have hlt := whirVerFsmEdge_lt he
  have hwEq : w = W g := hlt.2.2
  have hmd4 : whirVerRowModeOf (W g) = .sFsmMathA ∨ whirVerRowModeOf (W g) = .sFsmMerkle ∨
      whirVerRowModeOf (W g) = .sFsmMathB ∨ whirVerRowModeOf (W g) = .sFsmCh := by
    have h := whirVerFsmEdge_some_iff (W := W) (g := g)
    rw [he] at h; rcases h.mp rfl with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inr h4))
  have hFields : u.step = (W g 1 0).toNat ∧ u.st = (W g 1 1).toNat ∧
      u.idx = W g 1 3 ∧ u.j = W g 1 4 ∧ u.a0 = W g 1 5 ∧ u.a1 = W g 1 6 ∧
      u.e = ⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩ ∧
      u.y = ⟨W g 2 5, W g 2 6, W g 2 7, W g 2 8, W g 2 9⟩ ∧
      v.step = (W g 1 7).toNat ∧ v.st = (W g 1 8).toNat ∧
      v.idx = W g 1 10 ∧ v.j = W g 1 11 ∧ v.a0 = W g 1 12 ∧ v.a1 = W g 1 13 := by
    unfold whirVerFsmEdge at he; dsimp only at he
    rcases hmd4 with h | h | h | h <;> (rw [h] at he; cases Option.some.inj he; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  refine
    { hst_lt := hstLt
      hstep_lt := hp.2.1
      hop_lt := hPos ▸ hwf.1
      hnxt_lt := hPos ▸ hwf.2.1
      hwStep := by rw [hwEq, hFields.1, gl_toNat_ofNat_self]
      hwSt := by rw [hwEq, hFields.2.1, gl_toNat_ofNat_self]
      hwIdx := by rw [hwEq, hFields.2.2.1]
      hwJ := by rw [hwEq, hFields.2.2.2.1]
      hwA0 := by rw [hwEq, hFields.2.2.2.2.1]
      hwA1 := by rw [hwEq, hFields.2.2.2.2.2.1]
      hwe0 := by rw [hwEq, hFields.2.2.2.2.2.2.1]
      hwe1 := by rw [hwEq, hFields.2.2.2.2.2.2.1]
      hwe2 := by rw [hwEq, hFields.2.2.2.2.2.2.1]
      hwe3 := by rw [hwEq, hFields.2.2.2.2.2.2.1]
      hwe4 := by rw [hwEq, hFields.2.2.2.2.2.2.1]
      hwy0 := by rw [hwEq, hFields.2.2.2.2.2.2.2.1]
      hwy1 := by rw [hwEq, hFields.2.2.2.2.2.2.2.1]
      hwy2 := by rw [hwEq, hFields.2.2.2.2.2.2.2.1]
      hwy3 := by rw [hwEq, hFields.2.2.2.2.2.2.2.1]
      hwy4 := by rw [hwEq, hFields.2.2.2.2.2.2.2.1]
      hwOp := hwEq ▸ hPh.2.1
      hwP0 := hwEq ▸ hPh.2.2.1
      hwP1 := hwEq ▸ hPh.2.2.2.1
      hwP2 := hwEq ▸ hPh.2.2.2.2.1
      hwNxt := hwEq ▸ hPh.2.2.2.2.2
      hvStep_lt := hlt.2.1.1
      hvSt_lt := hlt.2.1.2
      hwStepN := by rw [hwEq, hFields.2.2.2.2.2.2.2.2.1, gl_toNat_ofNat_self]
      hwStN := by rw [hwEq, hFields.2.2.2.2.2.2.2.2.2.1, gl_toNat_ofNat_self]
      hwIdxN := by rw [hwEq, hFields.2.2.2.2.2.2.2.2.2.2.1]
      hwJN := by rw [hwEq, hFields.2.2.2.2.2.2.2.2.2.2.2.1]
      hwA0N := by rw [hwEq, hFields.2.2.2.2.2.2.2.2.2.2.2.2.1]
      hwA1N := by rw [hwEq, hFields.2.2.2.2.2.2.2.2.2.2.2.2.2] }

private theorem fsmMerkle_eN_yN_eq (w : MacroRow Goldilocks) (k0 : Fin 7)
    (hk1 : (match k0.val with | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
                              | 4 => w 2 18 | 5 => w 1 2 | _ => w 1 9) = 1)
    (hk0 : ∀ j : Fin 7, j ≠ k0 →
      (match j.val with | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
                        | 4 => w 2 18 | 5 => w 1 2 | _ => w 1 9) = 0)
    (hne17 : 12 + k0.val ≠ 17) :
    (⟨fsmEn .sFsmMerkle w 0, fsmEn .sFsmMerkle w 1, fsmEn .sFsmMerkle w 2,
      fsmEn .sFsmMerkle w 3, fsmEn .sFsmMerkle w 4⟩ : GoldilocksExt5) =
    (if 12 + k0.val = 13 then ⟨w 2 0 + 1, w 2 1, w 2 2, w 2 3, w 2 4⟩
     else if 12 + k0.val = 15 then ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩
     else if 12 + k0.val = 16 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
     else ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩) ∧
    (⟨fsmYn .sFsmMerkle w 0, fsmYn .sFsmMerkle w 1, fsmYn .sFsmMerkle w 2,
      fsmYn .sFsmMerkle w 3, fsmYn .sFsmMerkle w 4⟩ : GoldilocksExt5) =
    ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
  have hev : ∀ j : Fin 7,
      (match j.val with | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
                        | 4 => w 2 18 | 5 => w 1 2 | _ => w 1 9) =
      if k0.val = j.val then 1 else 0 := fun j => by
    by_cases h : k0.val = j.val
    · have hj : j = k0 := Fin.ext h.symm; subst hj; simp [hk1]
    · have hj : j ≠ k0 := fun heq => h (congrArg Fin.val heq).symm; simp [h, hk0 j hj]
  have h5 : w 1 2 = 0 := by
    have := hev ⟨5, by decide⟩; change w 1 2 = if k0.val = 5 then 1 else 0 at this
    rw [this]; simp [show k0.val ≠ 5 by omega]
  have hyn : (⟨fsmYn .sFsmMerkle w 0, fsmYn .sFsmMerkle w 1, fsmYn .sFsmMerkle w 2,
      fsmYn .sFsmMerkle w 3, fsmYn .sFsmMerkle w 4⟩ : GoldilocksExt5) =
      ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
    unfold fsmYn; dsimp only; rw [h5]
    rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one, sub_zero, one_mul]; rfl)
  refine ⟨?_, hyn⟩
  have h0 : w 2 14 = if k0.val = 0 then 1 else 0 := hev 0
  have h1 : w 2 15 = if k0.val = 1 then 1 else 0 := hev 1
  have h2 : w 2 16 = if k0.val = 2 then 1 else 0 := hev 2
  have h3 : w 2 17 = if k0.val = 3 then 1 else 0 := hev 3
  have h4 : w 2 18 = if k0.val = 4 then 1 else 0 := hev 4
  have h6 : w 1 9 = if k0.val = 6 then 1 else 0 := hev 6
  change ({ c0 := (w 2 14 + w 2 15 + w 2 16 + w 1 9) * w 2 0 + w 2 15 + w 2 17 * w 0 15 + w 2 18 * w 0 0,
            c1 := (w 2 14 + w 2 15 + w 2 16 + w 1 9) * w 2 1 + 0 + w 2 17 * w 0 16 + w 2 18 * w 0 1,
            c2 := (w 2 14 + w 2 15 + w 2 16 + w 1 9) * w 2 2 + 0 + w 2 17 * w 0 17 + w 2 18 * w 0 2,
            c3 := (w 2 14 + w 2 15 + w 2 16 + w 1 9) * w 2 3 + 0 + w 2 17 * w 0 18 + w 2 18 * w 0 3,
            c4 := (w 2 14 + w 2 15 + w 2 16 + w 1 9) * w 2 4 + 0 + w 2 17 * w 0 19 + w 2 18 * w 0 4 } : GoldilocksExt5) = _
  rw [h0, h1, h2, h3, h4, h6]
  have hkLt := k0.isLt
  by_cases c1 : k0.val = 1
  · simp only [c1, show ¬(1 = 0) by decide, show ¬(1 = 2) by decide, show ¬(1 = 3) by decide,
      show ¬(1 = 4) by decide, show ¬(1 = 6) by decide, show 12 + 1 = 13 by decide, ↓reduceIte]
    rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)
  · by_cases c3 : k0.val = 3
    · simp only [c3, show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide,
        show ¬(3 = 4) by decide, show ¬(3 = 6) by decide, show ¬(12 + 3 = 13) by decide,
        show 12 + 3 = 15 by decide, ↓reduceIte]
      rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)
    · by_cases c4 : k0.val = 4
      · simp only [c4, show ¬(4 = 0) by decide, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide,
          show ¬(4 = 3) by decide, show ¬(4 = 6) by decide, show ¬(12 + 4 = 13) by decide,
          show ¬(12 + 4 = 15) by decide, show 12 + 4 = 16 by decide, ↓reduceIte]
        rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)
      · have hbase : (if k0.val = 0 then (1 : Goldilocks) else 0) + 0 +
            (if k0.val = 2 then 1 else 0) + (if k0.val = 6 then 1 else 0) = 1 := by
          have : k0.val = 0 ∨ k0.val = 2 ∨ k0.val = 6 := by omega
          rcases this with h | h | h <;> (rw [h]; decide)
        simp only [c1, c3, c4, show ¬(12 + k0.val = 13) by omega, show ¬(12 + k0.val = 15) by omega,
          show ¬(12 + k0.val = 16) by omega, ↓reduceIte, hbase]
        rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)

private theorem fsmEn_sFsmCh_eval (w : MacroRow Goldilocks)
    {o0 o3 o7 o9 o10 o12 o13 o18 : Goldilocks}
    (h0 : fsmChOh w ⟨0, by decide⟩ = o0) (h3 : fsmChOh w ⟨3, by decide⟩ = o3)
    (h7 : fsmChOh w ⟨7, by decide⟩ = o7) (h9 : fsmChOh w ⟨9, by decide⟩ = o9)
    (h10 : fsmChOh w ⟨10, by decide⟩ = o10) (h12 : fsmChOh w ⟨12, by decide⟩ = o12)
    (h13 : fsmChOh w ⟨13, by decide⟩ = o13) (h18 : fsmChOh w ⟨18, by decide⟩ = o18) :
    let eB04 := o0 + o3
    let eMrg := o7 + o9
    let eKeep := (1 : Goldilocks) - eB04 - eMrg - o10 - o12 - o13 - o18
    (⟨fsmEn .sFsmCh w 0, fsmEn .sFsmCh w 1, fsmEn .sFsmCh w 2,
      fsmEn .sFsmCh w 3, fsmEn .sFsmCh w 4⟩ : GoldilocksExt5) =
    ⟨eKeep * w 2 0 + (eB04 + o12) * w 0 0 + eMrg + o10 * w 0 1 + o13 * w 2 1 + o18 * w 1 5,
     eKeep * w 2 1 + (eB04 + o12) * w 0 1 + eMrg * w 2 5 + o10 * (w 0 2 + 1) + o13 * w 2 2,
     eKeep * w 2 2 + (eB04 + o12) * w 0 2 + o7 * w 2 2 + o9 * w 2 1 + o10 * w 0 3 + o13 * w 2 3,
     eKeep * w 2 3 + (eB04 + o12) * w 0 3 + o7 * w 2 3 + (o9 * (w 2 2 - w 1 19)) * inv2Base + o10 * w 0 4 + o13 * w 2 4,
     eKeep * w 2 4 + o12 * w 0 4 + o13 * w 1 5⟩ := by
  dsimp only; rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold fsmEn; dsimp only; rw [show (0 : Fin 5).val = 0 from rfl]; simp only [h0, h3, h7, h9, h10, h12, h13, h18]
  · unfold fsmEn; dsimp only; rw [show (1 : Fin 5).val = 1 from rfl]; simp only [h0, h3, h7, h9, h10, h12, h13, h18]
  · unfold fsmEn; dsimp only; rw [show (2 : Fin 5).val = 2 from rfl]; simp only [h0, h3, h7, h9, h10, h12, h13, h18]
  · unfold fsmEn; dsimp only; rw [show (3 : Fin 5).val = 3 from rfl]; simp only [h0, h3, h7, h9, h10, h12, h13, h18]
  · unfold fsmEn; dsimp only; rw [show (4 : Fin 5).val = 4 from rfl]; simp only [h0, h3, h7, h9, h10, h12, h13, h18]

private theorem fsmYn_sFsmCh_eval (w : MacroRow Goldilocks)
    {o7 o9 : Goldilocks}
    (h7 : fsmChOh w ⟨7, by decide⟩ = o7) (h9 : fsmChOh w ⟨9, by decide⟩ = o9) :
    (⟨fsmYn .sFsmCh w 0, fsmYn .sFsmCh w 1, fsmYn .sFsmCh w 2,
      fsmYn .sFsmCh w 3, fsmYn .sFsmCh w 4⟩ : GoldilocksExt5) =
    ⟨w 2 5 + Goldilocks.ofNat 26 * (o7 + o9), w 2 6, w 2 7, w 2 8, w 2 9⟩ := by
  rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold fsmYn; change (if (0 == 0) = true then w 2 5 + Goldilocks.ofNat 26 * (fsmChOh w ⟨7, by decide⟩ + fsmChOh w ⟨9, by decide⟩) else w 2 5) = _; simp only [beq_self_eq_true, ↓reduceIte, h7, h9]
  · unfold fsmYn; change (if (1 == 0) = true then _ else w 2 6) = w 2 6; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  · unfold fsmYn; change (if (2 == 0) = true then _ else w 2 7) = w 2 7; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  · unfold fsmYn; change (if (3 == 0) = true then _ else w 2 8) = w 2 8; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  · unfold fsmYn; change (if (4 == 0) = true then _ else w 2 9) = w 2 9; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]

private theorem fsmCh_eN_yN_eq (w : MacroRow Goldilocks) (k0 : Fin 20)
    (hk1 : fsmChOh w k0 = 1) (hk0 : ∀ j : Fin 20, j ≠ k0 → fsmChOh w j = 0) :
    (⟨fsmEn .sFsmCh w 0, fsmEn .sFsmCh w 1, fsmEn .sFsmCh w 2,
      fsmEn .sFsmCh w 3, fsmEn .sFsmCh w 4⟩ : GoldilocksExt5) =
    (if opChPubIo + k0.val = 19 ∨ opChPubIo + k0.val = 22 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, 0⟩
     else if opChPubIo + k0.val = 26 then ⟨1, w 2 5, w 2 2, w 2 3, 0⟩
     else if opChPubIo + k0.val = 28 then ⟨1, w 2 5, w 2 1, (w 2 2 - w 1 19) * inv2Base, 0⟩
     else if opChPubIo + k0.val = 29 then ⟨w 0 1, w 0 2 + 1, w 0 3, w 0 4, 0⟩
     else if opChPubIo + k0.val = 31 then ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
     else if opChPubIo + k0.val = 32 then ⟨w 2 1, w 2 2, w 2 3, w 2 4, w 1 5⟩
     else if opChPubIo + k0.val = 37 then ⟨w 1 5, 0, 0, 0, 0⟩
     else ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩) ∧
    (⟨fsmYn .sFsmCh w 0, fsmYn .sFsmCh w 1, fsmYn .sFsmCh w 2,
      fsmYn .sFsmCh w 3, fsmYn .sFsmCh w 4⟩ : GoldilocksExt5) =
    (if opChPubIo + k0.val = 26 ∨ opChPubIo + k0.val = 28 then
      ⟨w 2 5 + Goldilocks.ofNat 26, w 2 6, w 2 7, w 2 8, w 2 9⟩
     else ⟨w 2 5, w 2 6, w 2 7, w 2 8, w 2 9⟩) := by
  have hAt : ∀ (j : Fin 20), fsmChOh w j = if k0.val = j.val then 1 else 0 := fun j => by
    by_cases h : k0.val = j.val
    · have hj : j = k0 := Fin.ext h.symm; subst hj; simp [hk1]
    · have hj : j ≠ k0 := fun heq => h (congrArg Fin.val heq).symm; simp [h, hk0 j hj]
  have h0 : fsmChOh w ⟨0, by decide⟩ = if k0.val = 0 then 1 else 0 := hAt ⟨0, by decide⟩
  have h3 : fsmChOh w ⟨3, by decide⟩ = if k0.val = 3 then 1 else 0 := hAt ⟨3, by decide⟩
  have h7 : fsmChOh w ⟨7, by decide⟩ = if k0.val = 7 then 1 else 0 := hAt ⟨7, by decide⟩
  have h9 : fsmChOh w ⟨9, by decide⟩ = if k0.val = 9 then 1 else 0 := hAt ⟨9, by decide⟩
  have h10 : fsmChOh w ⟨10, by decide⟩ = if k0.val = 10 then 1 else 0 := hAt ⟨10, by decide⟩
  have h12 : fsmChOh w ⟨12, by decide⟩ = if k0.val = 12 then 1 else 0 := hAt ⟨12, by decide⟩
  have h13 : fsmChOh w ⟨13, by decide⟩ = if k0.val = 13 then 1 else 0 := hAt ⟨13, by decide⟩
  have h18 : fsmChOh w ⟨18, by decide⟩ = if k0.val = 18 then 1 else 0 := hAt ⟨18, by decide⟩
  unfold opChPubIo
  constructor
  · rw [fsmEn_sFsmCh_eval w h0 h3 h7 h9 h10 h12 h13 h18]
    by_cases c03 : k0.val = 0 ∨ k0.val = 3
    · have h03 : (if k0.val = 0 then (1 : Goldilocks) else 0) + (if k0.val = 3 then 1 else 0) = 1 := by
        rcases c03 with h | h <;> (rw [h]; decide)
      simp only [show 19 + k0.val = 19 ∨ 19 + k0.val = 22 by omega,
        show k0.val ≠ 7 by omega, show k0.val ≠ 9 by omega, show k0.val ≠ 10 by omega,
        show k0.val ≠ 12 by omega, show k0.val ≠ 13 by omega, show k0.val ≠ 18 by omega,
        h03, ↓reduceIte]
      rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)
    · by_cases c7 : k0.val = 7
      · simp only [c7, show ¬(19 + 7 = 19 ∨ 19 + 7 = 22) by decide, show 19 + 7 = 26 by decide,
          show ¬(7 = 0) by decide, show ¬(7 = 3) by decide, show ¬(7 = 9) by decide,
          show ¬(7 = 10) by decide, show ¬(7 = 12) by decide, show ¬(7 = 13) by decide,
          show ¬(7 = 18) by decide, ↓reduceIte]
        rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)
      · by_cases c9 : k0.val = 9
        · simp only [c9, show ¬(19 + 9 = 19 ∨ 19 + 9 = 22) by decide, show ¬(19 + 9 = 26) by decide,
            show 19 + 9 = 28 by decide, show ¬(9 = 0) by decide, show ¬(9 = 3) by decide,
            show ¬(9 = 7) by decide, show ¬(9 = 10) by decide, show ¬(9 = 12) by decide,
            show ¬(9 = 13) by decide, show ¬(9 = 18) by decide, ↓reduceIte]
          rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
          all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)
        · by_cases c10 : k0.val = 10
          · simp only [c10, show ¬(19 + 10 = 19 ∨ 19 + 10 = 22) by decide, show ¬(19 + 10 = 26) by decide,
              show ¬(19 + 10 = 28) by decide, show 19 + 10 = 29 by decide,
              show ¬(10 = 0) by decide, show ¬(10 = 3) by decide, show ¬(10 = 7) by decide,
              show ¬(10 = 9) by decide, show ¬(10 = 12) by decide, show ¬(10 = 13) by decide,
              show ¬(10 = 18) by decide, ↓reduceIte]
            rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
            all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)
          · by_cases c12 : k0.val = 12
            · simp only [c12, show ¬(19 + 12 = 19 ∨ 19 + 12 = 22) by decide, show ¬(19 + 12 = 26) by decide,
                show ¬(19 + 12 = 28) by decide, show ¬(19 + 12 = 29) by decide, show 19 + 12 = 31 by decide,
                show ¬(12 = 0) by decide, show ¬(12 = 3) by decide, show ¬(12 = 7) by decide,
                show ¬(12 = 9) by decide, show ¬(12 = 10) by decide, show ¬(12 = 13) by decide,
                show ¬(12 = 18) by decide, ↓reduceIte]
              rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
              all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)
            · by_cases c13 : k0.val = 13
              · simp only [c13, show ¬(19 + 13 = 19 ∨ 19 + 13 = 22) by decide, show ¬(19 + 13 = 26) by decide,
                  show ¬(19 + 13 = 28) by decide, show ¬(19 + 13 = 29) by decide, show ¬(19 + 13 = 31) by decide,
                  show 19 + 13 = 32 by decide, show ¬(13 = 0) by decide, show ¬(13 = 3) by decide,
                  show ¬(13 = 7) by decide, show ¬(13 = 9) by decide, show ¬(13 = 10) by decide,
                  show ¬(13 = 12) by decide, show ¬(13 = 18) by decide, ↓reduceIte]
                rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
                all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)
              · by_cases c18 : k0.val = 18
                · simp only [c18, show ¬(19 + 18 = 19 ∨ 19 + 18 = 22) by decide, show ¬(19 + 18 = 26) by decide,
                    show ¬(19 + 18 = 28) by decide, show ¬(19 + 18 = 29) by decide, show ¬(19 + 18 = 31) by decide,
                    show ¬(19 + 18 = 32) by decide, show 19 + 18 = 37 by decide,
                    show ¬(18 = 0) by decide, show ¬(18 = 3) by decide, show ¬(18 = 7) by decide,
                    show ¬(18 = 9) by decide, show ¬(18 = 10) by decide, show ¬(18 = 12) by decide,
                    show ¬(18 = 13) by decide, ↓reduceIte]
                  rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; ring)
                · simp only [show ¬(19 + k0.val = 19 ∨ 19 + k0.val = 22) by omega,
                    show ¬(19 + k0.val = 26) by omega, show ¬(19 + k0.val = 28) by omega,
                    show ¬(19 + k0.val = 29) by omega, show ¬(19 + k0.val = 31) by omega,
                    show ¬(19 + k0.val = 32) by omega, show ¬(19 + k0.val = 37) by omega,
                    show k0.val ≠ 0 by omega, show k0.val ≠ 3 by omega,
                    c7, c9, c10, c12, c13, c18, ↓reduceIte]
                  rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  all_goals (apply toZMod_injective; simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_sub, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one, add_zero, zero_mul, one_mul, sub_zero])
  · rw [fsmYn_sFsmCh_eval w h7 h9]
    by_cases c79 : k0.val = 7 ∨ k0.val = 9
    · have h79 : (if k0.val = 7 then (1 : Goldilocks) else 0) + (if k0.val = 9 then 1 else 0) = 1 := by
        rcases c79 with h | h <;> (rw [h]; decide)
      simp only [show 19 + k0.val = 26 ∨ 19 + k0.val = 28 by omega, h79, ↓reduceIte]
      rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, rfl, rfl, rfl, rfl⟩
      apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one, mul_one]
    · simp only [show ¬(19 + k0.val = 26 ∨ 19 + k0.val = 28) by omega,
        show k0.val ≠ 7 by omega, show k0.val ≠ 9 by omega, ↓reduceIte]
      rw [GoldilocksExt5.mk.injEq]; refine ⟨?_, rfl, rfl, rfl, rfl⟩
      apply toZMod_injective
      simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, mul_zero, add_zero]

private theorem list_mem_at {α : Type*} {xs : List α} {x : α} (i : ℕ) (hi : i < xs.length)
    (hx : x = xs[i]'hi) : x ∈ xs := hx ▸ List.getElem_mem hi

private theorem whirVer_fsmCh_rpc8 {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    {g : Fin (2 ^ (m - 2))} (hmd : whirVerRowModeOf (W g) = .sFsmCh)
    {k0 : Fin 20} (hk0 : ∀ j : Fin 20, j ≠ k0 → fsmChOh (W g) j = 0)
    (h8 : fsmChOh (W g) ⟨8, by decide⟩ = 1) :
    (∀ k : Fin 8, (W g 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32) ∧
    (let pb := ((Goldilocks.ofNat 8).mul (W g 2 5) |>.add (W g 1 18)).toNat
     let packTable := packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0)
     packTable pb =
       ((W g 0 0).toNat.toUInt64 ||| ((W g 0 1).toNat.toUInt64 <<< 32),
        (W g 0 2).toNat.toUInt64 ||| ((W g 0 3).toNat.toUInt64 <<< 32)) ∧
     packTable (pb + 1) =
       ((W g 0 4).toNat.toUInt64 ||| ((W g 0 5).toNat.toUInt64 <<< 32),
        (W g 0 6).toNat.toUInt64 ||| ((W g 0 7).toNat.toUInt64 <<< 32))) := by
  have hChMem : ∀ it ∈ fsmChBusItems (W g), it ∈ whirVerTraceBusItems cfg.phaseTable W := fun it hit =>
    List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by unfold whirVerRowBusItems; dsimp only; rw [hmd]; exact hit⟩
  have hk8 : k0 = ⟨8, by decide⟩ := by
    by_contra hne; rw [hk0 ⟨8, by decide⟩ (Ne.symm hne)] at h8; exact absurd h8 (by decide)
  have h90 : fsmChOh (W g) ⟨9, by decide⟩ = 0 := hk0 ⟨9, by decide⟩ (by rw [hk8]; decide)
  have hisSib : fsmChOh (W g) ⟨8, by decide⟩ + fsmChOh (W g) ⟨9, by decide⟩ = 1 := by rw [h8, h90]; decide
  have hpbEq : Goldilocks.ofNat 8 * W g 2 5 + W g 1 18 + Goldilocks.ofNat 2 * fsmChOh (W g) ⟨9, by decide⟩ =
      ((Goldilocks.ofNat 8).mul (W g 2 5) |>.add (W g 1 18)) := by
    rw [h90]; apply toZMod_injective
    change (Goldilocks.ofNat 8 * W g 2 5 + W g 1 18 + Goldilocks.ofNat 2 * 0).toZMod =
      (Goldilocks.ofNat 8 * W g 2 5 + W g 1 18).toZMod
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero]; ring
  have hex0 : (1, tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, Goldilocks.ofNat 4,
      W g 0 0, W g 0 1, W g 0 2, W g 0 3, ((Goldilocks.ofNat 8).mul (W g 2 5) |>.add (W g 1 18))]) ∈
      whirVerTraceBusItems cfg.phaseTable W := by
    have hEq : ((1 : Goldilocks), tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, Goldilocks.ofNat 4,
        W g 0 0, W g 0 1, W g 0 2, W g 0 3, ((Goldilocks.ofNat 8).mul (W g 2 5) |>.add (W g 1 18))]) =
        (fsmChOh (W g) ⟨8, by decide⟩ + fsmChOh (W g) ⟨9, by decide⟩, tagPackCall,
        [Goldilocks.ofNat 4 * W g 1 0, Goldilocks.ofNat 4, W g 0 0, W g 0 1, W g 0 2, W g 0 3,
         Goldilocks.ofNat 8 * W g 2 5 + W g 1 18 + Goldilocks.ofNat 2 * fsmChOh (W g) ⟨9, by decide⟩]) := by
      rw [hisSib, hpbEq]
    rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 13 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
  have hex1 : (1, tagPackCall, [Goldilocks.ofNat 4 * W g 1 0 + 1, Goldilocks.ofNat 4,
      W g 0 4, W g 0 5, W g 0 6, W g 0 7, ((Goldilocks.ofNat 8).mul (W g 2 5) |>.add (W g 1 18)) + 1]) ∈
      whirVerTraceBusItems cfg.phaseTable W := by
    have hEq : ((1 : Goldilocks), tagPackCall, [Goldilocks.ofNat 4 * W g 1 0 + 1, Goldilocks.ofNat 4,
        W g 0 4, W g 0 5, W g 0 6, W g 0 7, ((Goldilocks.ofNat 8).mul (W g 2 5) |>.add (W g 1 18)) + 1]) =
        (fsmChOh (W g) ⟨8, by decide⟩ + fsmChOh (W g) ⟨9, by decide⟩, tagPackCall,
        [Goldilocks.ofNat 4 * W g 1 0 + 1, Goldilocks.ofNat 4, W g 0 4, W g 0 5, W g 0 6, W g 0 7,
         Goldilocks.ofNat 8 * W g 2 5 + W g 1 18 + Goldilocks.ofNat 2 * fsmChOh (W g) ⟨9, by decide⟩ + 1]) := by
      rw [hisSib, hpbEq]
    rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 14 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
  rcases C.toSharedCoproc.tagPackCall_sound hex0 with
    ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, h1, h2, h3, hpbLt, hpt0⟩ | ⟨hm, _⟩
  all_goals try exact absurd hm (by decide)
  rcases C.toSharedCoproc.tagPackCall_sound hex1 with
    ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h4, h5, h6, h7', _, hpt1⟩ | ⟨hm, _⟩
  all_goals try exact absurd hm (by decide)
  have hpb1 : (((Goldilocks.ofNat 8).mul (W g 2 5) |>.add (W g 1 18)) + 1).toNat =
      ((Goldilocks.ofNat 8).mul (W g 2 5) |>.add (W g 1 18)).toNat + 1 := by
    have hE : ((Goldilocks.ofNat 8).mul (W g 2 5) |>.add (W g 1 18)) + 1 =
        Goldilocks.ofNat (((Goldilocks.ofNat 8).mul (W g 2 5) |>.add (W g 1 18)).toNat + 1) :=
      toZMod_injective (by
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, wv_gl_toZMod_eq_natCast_toNat]
        push_cast; rfl)
    rw [hE, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  rw [hpb1] at hpt1
  exact ⟨fun k => match k with
    | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
    | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7', hpt0, hpt1⟩

private theorem whirVer_fsmCh_rpc9 {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hPhWf : phaseTableWellFormed cfg.phaseTable)
    {g : Fin (2 ^ (m - 2))} {u v : FsmExecVertex}
    (hdr : WhirVerRowHeader cfg u v (W g))
    (hmd : whirVerRowModeOf (W g) = .sFsmCh)
    {k0 : Fin 20} (hk0 : ∀ j : Fin 20, j ≠ k0 → fsmChOh (W g) j = 0)
    (hopN : cfg.phaseTable[u.st]!.op = opChPubIo + k0.val)
    (h9 : fsmChOh (W g) ⟨9, by decide⟩ = 1) :
    (W g 1 19).toNat < 2 ∧
    (∀ k : Fin 8, (W g 0 ⟨k.val, by omega⟩).toNat < 2 ^ 32) ∧
    (let pb := (((Goldilocks.ofNat 8).mul (W g 2 5)).add (W g 1 18) |>.add (Goldilocks.ofNat 2)).toNat
     let packTable := packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0)
     packTable pb =
       ((W g 0 0).toNat.toUInt64 ||| ((W g 0 1).toNat.toUInt64 <<< 32),
        (W g 0 2).toNat.toUInt64 ||| ((W g 0 3).toNat.toUInt64 <<< 32)) ∧
     packTable (pb + 1) =
       ((W g 0 4).toNat.toUInt64 ||| ((W g 0 5).toNat.toUInt64 <<< 32),
        (W g 0 6).toNat.toUInt64 ||| ((W g 0 7).toNat.toUInt64 <<< 32))) ∧
    (let hNode := (W g 2 5).toNat
     let child := b2TableOfTrace W (W g 2 0).toNat
     let sibOff := if (W g 1 19).toNat == 0 then 4 else 0
     let sib := packTableDigest (packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0)) (8 * hNode + sibOff)
     let (leftD, rightD) := if (W g 1 19).toNat == 0 then (child, sib) else (sib, child)
     b2TableOfTrace W hNode = Blake2bDomain.whirNode.compressPair leftD rightD) := by
  have hChMem : ∀ it ∈ fsmChBusItems (W g), it ∈ whirVerTraceBusItems cfg.phaseTable W := fun it hit =>
    List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by unfold whirVerRowBusItems; dsimp only; rw [hmd]; exact hit⟩
  have hPos : cfg.phaseTable[u.st]! = cfg.phaseTable[u.st]'hdr.hst_lt := getElem!_pos cfg.phaseTable u.st hdr.hst_lt
  have hwf := hPhWf.2 u.st hdr.hst_lt
  have hk9 : k0 = ⟨9, by decide⟩ := by
    by_contra hne; rw [hk0 ⟨9, by decide⟩ (Ne.symm hne)] at h9; exact absurd h9 (by decide)
  have h80 : fsmChOh (W g) ⟨8, by decide⟩ = 0 := hk0 ⟨8, by decide⟩ (by rw [hk9]; decide)
  have hisSib : fsmChOh (W g) ⟨8, by decide⟩ + fsmChOh (W g) ⟨9, by decide⟩ = 1 := by rw [h80, h9]; decide
  have hop28 : (cfg.phaseTable[u.st]'hdr.hst_lt).op = opChMrkMergeSib1 := by
    rw [← hPos, hopN, hk9]; decide
  have hp1Cases := hwf.2.2.2 hop28
  have hp1Eq : W g 1 19 = (cfg.phaseTable[u.st]'hdr.hst_lt).p1 := hdr.hwP1.trans (by rw [hPos])
  have hp1Bool : W g 1 19 = 0 ∨ W g 1 19 = 1 := by rw [hp1Eq]; exact hp1Cases
  have hpbEq : Goldilocks.ofNat 8 * W g 2 5 + W g 1 18 + Goldilocks.ofNat 2 * fsmChOh (W g) ⟨9, by decide⟩ =
      (((Goldilocks.ofNat 8).mul (W g 2 5)).add (W g 1 18) |>.add (Goldilocks.ofNat 2)) := by
    rw [h9]; apply toZMod_injective
    change (Goldilocks.ofNat 8 * W g 2 5 + W g 1 18 + Goldilocks.ofNat 2 * 1).toZMod =
      (Goldilocks.ofNat 8 * W g 2 5 + W g 1 18 + Goldilocks.ofNat 2).toZMod
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_one]; ring
  have hex0 : (1, tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, Goldilocks.ofNat 4,
      W g 0 0, W g 0 1, W g 0 2, W g 0 3,
      (((Goldilocks.ofNat 8).mul (W g 2 5)).add (W g 1 18) |>.add (Goldilocks.ofNat 2))]) ∈
      whirVerTraceBusItems cfg.phaseTable W := by
    have hEq : ((1 : Goldilocks), tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, Goldilocks.ofNat 4,
        W g 0 0, W g 0 1, W g 0 2, W g 0 3,
        (((Goldilocks.ofNat 8).mul (W g 2 5)).add (W g 1 18) |>.add (Goldilocks.ofNat 2))]) =
        (fsmChOh (W g) ⟨8, by decide⟩ + fsmChOh (W g) ⟨9, by decide⟩, tagPackCall,
        [Goldilocks.ofNat 4 * W g 1 0, Goldilocks.ofNat 4, W g 0 0, W g 0 1, W g 0 2, W g 0 3,
         Goldilocks.ofNat 8 * W g 2 5 + W g 1 18 + Goldilocks.ofNat 2 * fsmChOh (W g) ⟨9, by decide⟩]) := by
      rw [hisSib, hpbEq]
    rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 13 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
  have hex1 : (1, tagPackCall, [Goldilocks.ofNat 4 * W g 1 0 + 1, Goldilocks.ofNat 4,
      W g 0 4, W g 0 5, W g 0 6, W g 0 7,
      (((Goldilocks.ofNat 8).mul (W g 2 5)).add (W g 1 18) |>.add (Goldilocks.ofNat 2)) + 1]) ∈
      whirVerTraceBusItems cfg.phaseTable W := by
    have hEq : ((1 : Goldilocks), tagPackCall, [Goldilocks.ofNat 4 * W g 1 0 + 1, Goldilocks.ofNat 4,
        W g 0 4, W g 0 5, W g 0 6, W g 0 7,
        (((Goldilocks.ofNat 8).mul (W g 2 5)).add (W g 1 18) |>.add (Goldilocks.ofNat 2)) + 1]) =
        (fsmChOh (W g) ⟨8, by decide⟩ + fsmChOh (W g) ⟨9, by decide⟩, tagPackCall,
        [Goldilocks.ofNat 4 * W g 1 0 + 1, Goldilocks.ofNat 4, W g 0 4, W g 0 5, W g 0 6, W g 0 7,
         Goldilocks.ofNat 8 * W g 2 5 + W g 1 18 + Goldilocks.ofNat 2 * fsmChOh (W g) ⟨9, by decide⟩ + 1]) := by
      rw [hisSib, hpbEq]
    rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 14 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
  rcases C.toSharedCoproc.tagPackCall_sound hex0 with
    ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, h1, h2, h3, hpbLt, hpt0⟩ | ⟨hm, _⟩
  all_goals try exact absurd hm (by decide)
  rcases C.toSharedCoproc.tagPackCall_sound hex1 with
    ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h4, h5, h6, h7', _, hpt1⟩ | ⟨hm, _⟩
  all_goals try exact absurd hm (by decide)
  have hpb1 : ((((Goldilocks.ofNat 8).mul (W g 2 5)).add (W g 1 18) |>.add (Goldilocks.ofNat 2)) + 1).toNat =
      (((Goldilocks.ofNat 8).mul (W g 2 5)).add (W g 1 18) |>.add (Goldilocks.ofNat 2)).toNat + 1 := by
    have hE : (((Goldilocks.ofNat 8).mul (W g 2 5)).add (W g 1 18) |>.add (Goldilocks.ofNat 2)) + 1 =
        Goldilocks.ofNat ((((Goldilocks.ofNat 8).mul (W g 2 5)).add (W g 1 18) |>.add (Goldilocks.ofNat 2)).toNat + 1) :=
      toZMod_injective (by
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, wv_gl_toZMod_eq_natCast_toNat]
        push_cast; rfl)
    rw [hE, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  rw [hpb1] at hpt1
  have hexM : (1, tagB2MerkleCall, [Goldilocks.ofNat 4 * W g 1 0 + Goldilocks.ofNat 2,
      W g 2 5, W g 2 0, W g 2 0, 1 + W g 1 19]) ∈ whirVerTraceBusItems cfg.phaseTable W := by
    have hEq : ((1 : Goldilocks), tagB2MerkleCall, [Goldilocks.ofNat 4 * W g 1 0 + Goldilocks.ofNat 2,
        W g 2 5, W g 2 0, W g 2 0, 1 + W g 1 19]) =
        (fsmChOh (W g) ⟨9, by decide⟩, tagB2MerkleCall, [Goldilocks.ofNat 4 * W g 1 0 + Goldilocks.ofNat 2,
        W g 2 5, W g 2 0, W g 2 0, 1 + W g 1 19]) := by rw [h9]
    rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 15 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
  have hM := C.tagB2MerkleCall_sound hexM
  refine ⟨by rcases hp1Bool with h | h <;> (rw [h]; decide),
    fun k => match k with
      | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
      | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7',
    ⟨hpt0, hpt1⟩, ?_⟩
  rcases hp1Bool with hp0 | hp1
  · have h1p : (1 : Goldilocks) + W g 1 19 = 1 := by rw [hp0]; decide
    have hN0 : (W g 1 19).toNat = 0 := by rw [hp0]; decide
    dsimp only; simp only [hN0, beq_self_eq_true, ↓reduceIte]
    rw [h1p] at hM
    rcases hM with ⟨hm, _⟩ | ⟨_, hbt⟩ | ⟨hm, _⟩
    · exact absurd hm (by decide)
    · exact hbt
    · exact absurd hm (by decide)
  · have h1p : (1 : Goldilocks) + W g 1 19 = Goldilocks.ofNat 2 := by rw [hp1]; decide
    have hN1 : (W g 1 19).toNat = 1 := by rw [hp1]; decide
    dsimp only; simp only [hN1, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [h1p] at hM
    rcases hM with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, hbt⟩
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact hbt

private theorem whirVer_fsmCh_rpc134 {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    {g : Fin (2 ^ (m - 2))} (hmd : whirVerRowModeOf (W g) = .sFsmCh) :
    (fsmChOh (W g) ⟨1, by decide⟩ = 1 →
      (W g 1 19).toNat < 2 ∧ (W g 3 0).toNat < 2 ∧ (W g 1 18 + W g 1 6).toNat < 2 ^ 32 ∧
      ((W g 3 0).toNat = 1 → (W g 2 0).toNat < numBlake2bDomains) ∧
      b2TableOfTrace W (W g 1 5).toNat =
        Blake2b.compress
          (if (W g 3 0).toNat == 1 then blake2bDomainH0 (W g 2 0).toNat else b2TableOfTrace W (W g 2 0).toNat)
          (packTableBlock (packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0)) (W g 1 5).toNat)
          (W g 1 18 + W g 1 6).toNat.toUInt64 0 ((W g 1 19).toNat == 1)) ∧
    (fsmChOh (W g) ⟨3, by decide⟩ = 1 →
      (W g 1 4).toNat < 4 ∧ digest64LaneLimbs (b2TableOfTrace W (W g 1 5).toNat) (W g 1 4).toNat = (W g 0 0, W g 0 1, W g 0 2, W g 0 3)) ∧
    (fsmChOh (W g) ⟨4, by decide⟩ = 1 →
      packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0) (W g 1 5).toNat =
        ((W g 1 6).toNat.toUInt64, (W g 2 0).toNat.toUInt64)) := by
  have hChMem : ∀ it ∈ fsmChBusItems (W g), it ∈ whirVerTraceBusItems cfg.phaseTable W := fun it hit =>
    List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by unfold whirVerRowBusItems; dsimp only; rw [hmd]; exact hit⟩
  refine ⟨fun h1 => ?_, fun h3 => ?_, fun h4 => ?_⟩
  · have hex : (1, tagB2Call, [Goldilocks.ofNat 4 * W g 1 0, W g 1 5, W g 1 18 + W g 1 6, W g 1 19, W g 3 0, W g 2 0]) ∈
        whirVerTraceBusItems cfg.phaseTable W := by
      have hEq : ((1 : Goldilocks), tagB2Call, [Goldilocks.ofNat 4 * W g 1 0, W g 1 5, W g 1 18 + W g 1 6, W g 1 19, W g 3 0, W g 2 0]) =
          (fsmChOh (W g) ⟨1, by decide⟩, tagB2Call, [Goldilocks.ofNat 4 * W g 1 0, W g 1 5, W g 1 18 + W g 1 6, W g 1 19, W g 3 0, W g 2 0]) := by rw [h1]
      rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 8 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
    obtain ⟨hfstLt, htloLt, hf0Lt, hdomLt, hcomp⟩ := C.toSharedCoproc.tagB2Call_sound hex
    refine ⟨hf0Lt, hfstLt, htloLt, hdomLt, ?_⟩
    have hIf : (if ((W g 3 0).toNat == 1) = true then blake2bDomainH0 (W g 2 0).toNat else b2TableOfTrace W (W g 2 0).toNat) =
        (if (W g 3 0).toNat = 1 then blake2bDomainH0 (W g 2 0).toNat else b2TableOfTrace W (W g 2 0).toNat) := by
      simp only [beq_iff_eq]
    have hf0Eq : ((W g 1 19).toNat == 1) = (W g 1 19 == Goldilocks.one) := by
      rcases (show (W g 1 19).toNat = 0 ∨ (W g 1 19).toNat = 1 by omega) with h0 | h1'
      · have hw0 : W g 1 19 = 0 := toZMod_injective (by rw [wv_gl_toZMod_eq_natCast_toNat, h0, Goldilocks.toZMod_zero]; rfl)
        rw [h0, hw0]; decide
      · have hw1 : W g 1 19 = 1 := toZMod_injective (by rw [wv_gl_toZMod_eq_natCast_toNat, h1', Goldilocks.toZMod_one]; rfl)
        rw [h1', hw1]; decide
    rw [hIf, hf0Eq]; exact hcomp
  · have hex : (1, tagB2Out, [W g 1 5, W g 1 4, W g 0 0, W g 0 1, W g 0 2, W g 0 3]) ∈
        whirVerTraceBusItems cfg.phaseTable W := by
      have hEq : ((1 : Goldilocks), tagB2Out, [W g 1 5, W g 1 4, W g 0 0, W g 0 1, W g 0 2, W g 0 3]) =
          (fsmChOh (W g) ⟨3, by decide⟩, tagB2Out, [W g 1 5, W g 1 4, W g 0 0, W g 0 1, W g 0 2, W g 0 3]) := by rw [h3]
      rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 7 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
    have hs := C.toSharedBlake2b.tagB2Out_sound hex
    exact ⟨hs.1, hs.2.2.2.2.2.2.2⟩
  · have hex : (1, tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, 0, W g 1 6, W g 2 0, W g 1 5, 0, 0]) ∈
        whirVerTraceBusItems cfg.phaseTable W := by
      have hEq : ((1 : Goldilocks), tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, 0, W g 1 6, W g 2 0, W g 1 5, 0, 0]) =
          (fsmChOh (W g) ⟨4, by decide⟩, tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, 0, W g 1 6, W g 2 0, W g 1 5, 0, 0]) := by rw [h4]
      rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 10 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
    rcases C.toSharedCoproc.tagPackCall_sound hex with
      ⟨_, _, _, _, _, hpt⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hpt
    all_goals exact absurd hm (by decide)

private theorem whirVer_fsmCh_rpc567 {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hPhWf : phaseTableWellFormed cfg.phaseTable)
    {g : Fin (2 ^ (m - 2))} {u v : FsmExecVertex}
    (hdr : WhirVerRowHeader cfg u v (W g))
    (hmd : whirVerRowModeOf (W g) = .sFsmCh)
    {k0 : Fin 20} (hk0 : ∀ j : Fin 20, j ≠ k0 → fsmChOh (W g) j = 0)
    (hopN : cfg.phaseTable[u.st]!.op = opChPubIo + k0.val) :
    (fsmChOh (W g) ⟨5, by decide⟩ = 1 →
      (W g 2 0).toNat < 2 ^ 32 ∧ (W g 2 1).toNat < 2 ^ 32 ∧
      (W g 2 2).toNat < 2 ^ 32 ∧ (W g 2 3).toNat < 2 ^ 32 ∧
      packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0) (W g 1 5).toNat =
        ((W g 2 0).toNat.toUInt64 ||| ((W g 2 1).toNat.toUInt64 <<< 32),
         (W g 2 2).toNat.toUInt64 ||| ((W g 2 3).toNat.toUInt64 <<< 32))) ∧
    (fsmChOh (W g) ⟨6, by decide⟩ = 1 →
      ((W g 1 18).toNat = splitModeU32 ∧ W g 1 12 = Goldilocks.ofNat ((W g 1 5).toNat % 2 ^ 32) ∧ W g 1 13 = Goldilocks.ofNat ((W g 1 5).toNat / 2 ^ 32)) ∨
      ((W g 1 18).toNat = splitModeByte ∧ W g 1 12 = Goldilocks.ofNat ((W g 1 5).toNat % 256) ∧ W g 1 13 = Goldilocks.ofNat ((W g 1 5).toNat / 256)) ∨
      ((W g 1 18).toNat = splitModeBit ∧ W g 1 12 = Goldilocks.ofNat ((W g 1 5).toNat % 2) ∧ W g 1 13 = Goldilocks.ofNat ((W g 1 5).toNat / 2))) ∧
    (fsmChOh (W g) ⟨7, by decide⟩ = 1 →
      b2TableOfTrace W (W g 2 5).toNat =
        Blake2bDomain.whirNode.compressPair (b2TableOfTrace W (W g 2 0).toNat) (b2TableOfTrace W (W g 2 1).toNat)) := by
  have hChMem : ∀ it ∈ fsmChBusItems (W g), it ∈ whirVerTraceBusItems cfg.phaseTable W := fun it hit =>
    List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by unfold whirVerRowBusItems; dsimp only; rw [hmd]; exact hit⟩
  have hPos : cfg.phaseTable[u.st]! = cfg.phaseTable[u.st]'hdr.hst_lt := getElem!_pos cfg.phaseTable u.st hdr.hst_lt
  have hwf := hPhWf.2 u.st hdr.hst_lt
  refine ⟨fun h5 => ?_, fun h6 => ?_, fun h7 => ?_⟩
  · have hex : (1, tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, Goldilocks.ofNat 4, W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 1 5]) ∈
        whirVerTraceBusItems cfg.phaseTable W := by
      have hEq : ((1 : Goldilocks), tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, Goldilocks.ofNat 4, W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 1 5]) =
          (fsmChOh (W g) ⟨5, by decide⟩, tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, Goldilocks.ofNat 4, W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 1 5]) := by rw [h5]
      rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 11 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
    rcases C.toSharedCoproc.tagPackCall_sound hex with
      ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, h0, h1, h2, h3, _, hpt⟩ | ⟨hm, _⟩
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
    · exact ⟨h0, h1, h2, h3, hpt⟩
    · exact absurd hm (by decide)
  · have hk6 : k0 = ⟨6, by decide⟩ := by
      by_contra hne; rw [hk0 ⟨6, by decide⟩ (Ne.symm hne)] at h6; exact absurd h6 (by decide)
    have hop25 : (cfg.phaseTable[u.st]'hdr.hst_lt).op = opChSplitU64 := by
      rw [← hPos, hopN, hk6]; decide
    have hp0Cases := hwf.2.2.1 hop25
    have hp0Eq : W g 1 18 = (cfg.phaseTable[u.st]'hdr.hst_lt).p0 := hdr.hwP0.trans (by rw [hPos])
    have hex : (1, tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, W g 1 18, W g 1 5, 0, W g 1 12, W g 1 13, 0]) ∈
        whirVerTraceBusItems cfg.phaseTable W := by
      have hEq : ((1 : Goldilocks), tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, W g 1 18, W g 1 5, 0, W g 1 12, W g 1 13, 0]) =
          (fsmChOh (W g) ⟨6, by decide⟩, tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, W g 1 18, W g 1 5, 0, W g 1 12, W g 1 13, 0]) := by rw [h6]
      rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 12 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
    rcases C.toSharedCoproc.tagPackCall_sound hex with
      ⟨hm, _⟩ | ⟨hm, _, _, ho0, ho1⟩ | ⟨hm, _, _, ho0, ho1⟩ | ⟨hm, _, _, ho0, ho1⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
    · exfalso; rw [hp0Eq] at hm
      rcases hp0Cases with h | h | h <;> (rw [h] at hm; exact absurd hm (by decide))
    · left; exact ⟨by rw [hm]; decide, ho0, ho1⟩
    · right; left; exact ⟨by rw [hm]; decide, ho0, ho1⟩
    · right; right; exact ⟨by rw [hm]; decide, ho0, ho1⟩
    · exfalso; rw [hp0Eq] at hm
      rcases hp0Cases with h | h | h <;> (rw [h] at hm; exact absurd hm (by decide))
    · exfalso; rw [hp0Eq] at hm
      rcases hp0Cases with h | h | h <;> (rw [h] at hm; exact absurd hm (by decide))
  · have hex : (1, tagB2MerkleCall, [Goldilocks.ofNat 4 * W g 1 0, W g 2 5, W g 2 0, W g 2 1, 0]) ∈
        whirVerTraceBusItems cfg.phaseTable W := by
      have hEq : ((1 : Goldilocks), tagB2MerkleCall, [Goldilocks.ofNat 4 * W g 1 0, W g 2 5, W g 2 0, W g 2 1, 0]) =
          (fsmChOh (W g) ⟨7, by decide⟩, tagB2MerkleCall, [Goldilocks.ofNat 4 * W g 1 0, W g 2 5, W g 2 0, W g 2 1, 0]) := by rw [h7]
      rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 9 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
    rcases C.tagB2MerkleCall_sound hex with ⟨_, hbt⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hbt
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)

private theorem whirVer_fsmCh_rpc10 {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    {g : Fin (2 ^ (m - 2))} (hmd : whirVerRowModeOf (W g) = .sFsmCh)
    (hAddrCh10 : fsmChOh (W g) ⟨10, by decide⟩ = 1 →
      (W g 1 18 + (W g 0 5 + fieldOfNat 256 * W g 0 6)).toNat < cfg.memSize)
    (h10 : fsmChOh (W g) ⟨10, by decide⟩ = 1) :
    (W g 0 5).toNat < 256 ∧ (W g 0 6).toNat < 16 ∧
    (W g 1 18 + (W g 0 5 + fieldOfNat 256 * W g 0 6)).toNat < cfg.memSize := by
  have hChMem : ∀ it ∈ fsmChBusItems (W g), it ∈ whirVerTraceBusItems cfg.phaseTable W := fun it hit =>
    List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by unfold whirVerRowBusItems; dsimp only; rw [hmd]; exact hit⟩
  have hex5 : (1, tagXor, [W g 0 5, 0, W g 0 5]) ∈ whirVerTraceBusItems cfg.phaseTable W := by
    have hEq : ((1 : Goldilocks), tagXor, [W g 0 5, 0, W g 0 5]) =
        (fsmChOh (W g) ⟨10, by decide⟩, tagXor, [W g 0 5, 0, W g 0 5]) := by rw [h10]
    rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 5 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
  have hex6 : (1, tagXor, [W g 0 6, Goldilocks.ofNat 240, W g 0 6 + Goldilocks.ofNat 240]) ∈
      whirVerTraceBusItems cfg.phaseTable W := by
    have hEq : ((1 : Goldilocks), tagXor, [W g 0 6, Goldilocks.ofNat 240, W g 0 6 + Goldilocks.ofNat 240]) =
        (fsmChOh (W g) ⟨10, by decide⟩, tagXor, [W g 0 6, Goldilocks.ofNat 240, W g 0 6 + Goldilocks.ofNat 240]) := by rw [h10]
    rw [hEq]; exact hChMem _ (by unfold fsmChBusItems; exact List.mem_append_right _ (list_mem_at 18 (by simp only [List.length_cons, List.length_nil]; decide) rfl))
  have hb5 := (C.hXorSound hex5).1
  have hb6 := C.hXorSound hex6
  have h6Lt : (W g 0 6).toNat < 16 := by
    have h6_256 := hb6.1
    have hc_256 := hb6.2.2.1
    have hadd : (W g 0 6 + Goldilocks.ofNat 240).toNat = (W g 0 6).toNat + 240 := by
      have hE : W g 0 6 + Goldilocks.ofNat 240 = Goldilocks.ofNat ((W g 0 6).toNat + 240) :=
        toZMod_injective (by
          rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, wv_gl_toZMod_eq_natCast_toNat]
          push_cast; rfl)
      rw [hE, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
    omega
  exact ⟨hb5, h6Lt, hAddrCh10 h10⟩

/-- Standalone `WhirVerChRpc` extraction on any `.sFsmCh` row `g` (factored out for clean heartbeat budget). -/
private theorem whirVer_fsmCh_rpc_sound {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (dag : Array DagEntry) (hSsa : DagEntriesSsa dag) (hPushOk : WhirVerDagPushOk W dag)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hNoColl : ¬ BadWhirVerDagHash W dag)
    {g : Fin (2 ^ (m - 2))} {u v : FsmExecVertex}
    (hdr : WhirVerRowHeader cfg u v (W g))
    (hmd : whirVerRowModeOf (W g) = .sFsmCh)
    {k0 : Fin 20} (hk0 : ∀ j : Fin 20, j ≠ k0 → fsmChOh (W g) j = 0)
    (hopN : cfg.phaseTable[u.st]!.op = opChPubIo + k0.val)
    (hAddrCh2 : fsmChOh (W g) ⟨2, by decide⟩ = 1 → (W g 1 18).toNat < cfg.memSize)
    (hAddrCh10 : fsmChOh (W g) ⟨10, by decide⟩ = 1 →
      (W g 1 18 + (W g 0 5 + fieldOfNat 256 * W g 0 6)).toNat < cfg.memSize) :
    WhirVerChRpc (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg.memSize
      (packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0))
      (b2TableOfTrace W) (dagRegsOfTrace W dag) (W g) := by
  have hDagRpc := (C.dag_and_ext5_sound dag hSsa hPushOk hCfgLen hCfgDig hNoColl).2 g hmd
  have h134 := whirVer_fsmCh_rpc134 C hmd
  have h567 := whirVer_fsmCh_rpc567 C hPhWf hdr hmd hk0 hopN
  exact
    { rpc0 := hDagRpc.1
      rpc1 := h134.1
      rpc2 := hAddrCh2
      rpc3 := h134.2.1
      rpc4 := h134.2.2
      rpc5 := h567.1
      rpc6 := h567.2.1
      rpc7 := h567.2.2
      rpc8 := whirVer_fsmCh_rpc8 C hmd hk0
      rpc9 := whirVer_fsmCh_rpc9 C hPhWf hdr hmd hk0 hopN
      rpc10 := whirVer_fsmCh_rpc10 C hmd hAddrCh10
      rpc11 := hDagRpc.2.1
      rpc12 := hDagRpc.2.2 }

/-- Factored 4-chip `WhirVerRowChip` builder parameterized by a `.sFsmCh` RPC callback. -/
private theorem whirVer_fsmRow_chip_core {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hValid : cfg.isValid = true) (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (pubIo : PubIoMap) (dagRegs : Nat → GoldilocksExt5)
    {g : Fin (2 ^ (m - 2))} {u v : FsmExecVertex} {w : MacroRow Goldilocks}
    (he : whirVerFsmEdge W g = some (u, v, w))
    (hAddrMa : whirVerRowModeOf (W g) = .sFsmMathA → (1 : Goldilocks) - W g 1 2 = 1 →
      (W g 1 18 + W g 1 19 * W g 1 5).toNat < cfg.memSize)
    (hAddrMb : whirVerRowModeOf (W g) = .sFsmMathB → W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17 = 1 →
      (W g 1 18 + (W g 2 14 + W g 2 15 + W g 2 17) * W g 1 4 + W g 2 16 * W g 1 5).toNat < cfg.memSize)
    (hAddrMk : whirVerRowModeOf (W g) = .sFsmMerkle → W g 2 14 + W g 2 15 + W g 2 17 + W g 2 18 = 1 →
      (W g 1 18 + W g 1 19 * W g 1 5).toNat < cfg.memSize)
    (hChRpc : WhirVerRowHeader cfg u v (W g) → whirVerRowModeOf (W g) = .sFsmCh →
      ∀ (k0 : Fin 20), (∀ j : Fin 20, j ≠ k0 → fsmChOh (W g) j = 0) →
      cfg.phaseTable[u.st]!.op = opChPubIo + k0.val →
      WhirVerChRpc pubIo cfg.memSize (packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0))
        (b2TableOfTrace W) dagRegs (W g)) :
    WhirVerRowChip pubIo cfg (packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0))
      (b2TableOfTrace W) dagRegs u v w := by
  have hdr := whirVer_fsmRow_header_sound C hValid hPhWf he
  have hwEq : w = W g := (whirVerFsmEdge_lt he).2.2
  have hSel0 := whirVer_fsmSel_zero_of_ne C (g := g)
  have hSelFma := (whirVer_selFsm_eq_one C (g := g)).2
  have hFmaOf : (whirVerRowModeOf (W g) = .sFsmMathA ∨ whirVerRowModeOf (W g) = .sFsmMerkle ∨
      whirVerRowModeOf (W g) = .sFsmMathB) →
      ∀ r ∈ ext5FmaBankResiduals (1 : Goldilocks)
        (fun k => W g 0 ⟨k.val, by omega⟩) (fun k => W g 0 ⟨5 + k.val, by omega⟩)
        (fun k => W g 0 ⟨10 + k.val, by omega⟩) (fun k => W g 0 ⟨15 + k.val, by omega⟩), r = Goldilocks.zero := by
    intro h3 r hr
    have hs1 := hSelFma h3
    exact C.hFsmSharedRes g r (by unfold whirVerFsmSharedResiduals; dsimp only; rw [hs1]; exact List.mem_cons_of_mem _ hr)
  have hOpOrd : cfg.phaseTable[u.st]!.op < Goldilocks.order := by
    have := hdr.hop_lt; unfold Goldilocks.order; omega
  subst hwEq
  unfold whirVerFsmEdge at he; dsimp only at he
  cases hmd : whirVerRowModeOf (W g) <;> rw [hmd] at he
  all_goals try (cases he; done)
  · -- `.sFsmMathA`
    obtain ⟨k0, hk1, hk0, hopW⟩ := fsmMathA_oh_oneHot C hmd
    have hopN : cfg.phaseTable[u.st]!.op = k0.val :=
      gl_ofNat_inj_of_lt hOpOrd (by have := k0.isLt; unfold Goldilocks.order; omega) (hdr.hwOp.symm.trans hopW)
    have hev : ∀ k : Fin 7,
        (match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17
                          | 4 => W g 2 18 | 5 => W g 2 19 | _ => W g 1 2) = if k = k0 then 1 else 0 := fun k => by
      by_cases h : k = k0
      · subst h; simp [hk1]
      · simp [h, hk0 k h]
    have hke : W g 2 15 + W g 2 17 + W g 2 19 + W g 1 2 =
        if k0.val = 1 ∨ k0.val = 3 ∨ k0.val = 5 ∨ k0.val = 6 then 1 else 0 := by
      have h1 : W g 2 15 = if (1 : Fin 7) = k0 then 1 else 0 := hev 1
      have h3 : W g 2 17 = if (3 : Fin 7) = k0 then 1 else 0 := hev 3
      have h5 : W g 2 19 = if (5 : Fin 7) = k0 then 1 else 0 := hev 5
      have h6 : W g 1 2 = if (6 : Fin 7) = k0 then 1 else 0 := hev 6
      rw [h1, h3, h5, h6]; fin_cases k0 <;> decide
    have hwy : W g 2 15 = if k0.val = 1 then 1 else 0 := by
      have h1 : W g 2 15 = if (1 : Fin 7) = k0 then 1 else 0 := hev 1
      rw [h1]; fin_cases k0 <;> decide
    have h10 : ∀ a b : Goldilocks, ((1 : Goldilocks) - 1) * a + 1 * b = b := fun a b => toZMod_injective (by
      simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one])
    have h01 : ∀ a b : Goldilocks, ((1 : Goldilocks) - 0) * a + 0 * b = a := fun a b => toZMod_injective (by
      simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
    have h10' : ∀ a b : Goldilocks, (1 : Goldilocks) * a + ((1 : Goldilocks) - 1) * b = a := fun a b => toZMod_injective (by
      simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one])
    have h01' : ∀ a b : Goldilocks, (0 : Goldilocks) * a + ((1 : Goldilocks) - 0) * b = b := fun a b => toZMod_injective (by
      simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
    exact WhirVerRowChip.mathA
      ((C.mode_iff g).2.2.2.2.2.2.2.2.2.1.mpr hmd)
      (hSel0.2.1 (by rw [hmd]; decide))
      (hSel0.2.2.2 (by rw [hmd]; decide))
      (hFmaOf (Or.inl hmd))
      (C.hFsmMathARes g)
      (hAddrMa hmd)
      (by cases Option.some.inj he; dsimp only [fsmEn]; rw [hopN, hke]; split_ifs <;> simp [h10, h01])
      (by cases Option.some.inj he; dsimp only [fsmYn]; rw [hopN, hwy]; split_ifs <;> simp [h10', h01'])
  · -- `.sFsmMerkle`
    obtain ⟨k0, hk1, hk0, hopW⟩ := fsmMerkle_oh_oneHot C hmd
    have hopN : cfg.phaseTable[u.st]!.op = 12 + k0.val :=
      gl_ofNat_inj_of_lt hOpOrd (by have := k0.isLt; unfold Goldilocks.order; omega) (hdr.hwOp.symm.trans hopW)
    have hMkPack : W g 2 15 = 1 →
        packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0) (W g 2 0).toNat =
          ((W g 1 6).toNat.toUInt64, (W g 2 19).toNat.toUInt64) := fun h15 => by
      have hex : (1, tagPackCall, [Goldilocks.ofNat 4 * W g 1 0, 0, W g 1 6, W g 2 19, W g 2 0, 0, 0]) ∈
          whirVerTraceBusItems cfg.phaseTable W := List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        unfold whirVerRowBusItems; dsimp only; rw [hmd]; unfold fsmMerkleBusItems
        rw [← h15]; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])⟩
      rcases C.toSharedCoproc.tagPackCall_sound hex with
        ⟨_, _, _, _, _, hpt⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
      · exact hpt
      all_goals exact absurd hm (by decide)
    exact WhirVerRowChip.merkle
      ((C.mode_iff g).2.2.2.2.2.2.2.2.2.2.1.mpr hmd)
      (hSel0.1 (by rw [hmd]; decide))
      (hSel0.2.2.2 (by rw [hmd]; decide))
      (hFmaOf (Or.inr (Or.inl hmd)))
      (C.hFsmMerkleRes g)
      (hAddrMk hmd)
      hMkPack
      (fun hne17 => by
        cases Option.some.inj he
        rw [hopN] at hne17 ⊢
        exact fsmMerkle_eN_yN_eq (W g) k0 hk1 hk0 hne17)
  · -- `.sFsmMathB`
    obtain ⟨k0, hk1, hk0, hopW⟩ := fsmMathB_oh_oneHot C hmd
    have hopN : cfg.phaseTable[u.st]!.op =
        (match k0.val with | 0 | 1 => 7 | 2 => 8 | 3 => 9 | 4 => 10 | _ => 11) :=
      gl_ofNat_inj_of_lt hOpOrd (by fin_cases k0 <;> (unfold Goldilocks.order; decide)) (hdr.hwOp.symm.trans hopW)
    have hev : ∀ k : Fin 7,
        (match k.val with | 0 => W g 2 14 | 1 => W g 2 15 | 2 => W g 2 16 | 3 => W g 2 17
                          | 4 => W g 2 18 | 5 => W g 1 2 | _ => W g 1 9) = if k = k0 then 1 else 0 := fun k => by
      by_cases h : k = k0
      · subst h; simp [hk1]
      · simp [h, hk0 k h]
    have hke : W g 2 18 + (W g 1 2 + W g 1 9) =
        if (match k0.val with | 0 | 1 => 7 | 2 => 8 | 3 => 9 | 4 => 10 | _ => 11) = 10 ∨
           (match k0.val with | 0 | 1 => 7 | 2 => 8 | 3 => 9 | 4 => 10 | _ => 11) = 11 then 1 else 0 := by
      have h4 : W g 2 18 = if (4 : Fin 7) = k0 then 1 else 0 := hev 4
      have h5 : W g 1 2 = if (5 : Fin 7) = k0 then 1 else 0 := hev 5
      have h6 : W g 1 9 = if (6 : Fin 7) = k0 then 1 else 0 := hev 6
      rw [h4, h5, h6]; fin_cases k0 <;> decide
    have hwy : W g 2 18 =
        if (match k0.val with | 0 | 1 => 7 | 2 => 8 | 3 => 9 | 4 => 10 | _ => 11) = 10 then 1 else 0 := by
      have h4 : W g 2 18 = if (4 : Fin 7) = k0 then 1 else 0 := hev 4
      rw [h4]; fin_cases k0 <;> decide
    have h10 : ∀ a b : Goldilocks, ((1 : Goldilocks) - 1) * a + 1 * b = b := fun a b => toZMod_injective (by
      simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one])
    have h01 : ∀ a b : Goldilocks, ((1 : Goldilocks) - 0) * a + 0 * b = a := fun a b => toZMod_injective (by
      simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
    have h10' : ∀ a b : Goldilocks, (1 : Goldilocks) * a + ((1 : Goldilocks) - 1) * b = a := fun a b => toZMod_injective (by
      simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one])
    have h01' : ∀ a b : Goldilocks, (0 : Goldilocks) * a + ((1 : Goldilocks) - 0) * b = b := fun a b => toZMod_injective (by
      simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, Goldilocks.toZMod_zero])
    exact WhirVerRowChip.mathB
      ((C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd)
      (hSel0.1 (by rw [hmd]; decide))
      (hSel0.2.1 (by rw [hmd]; decide))
      (hSel0.2.2.2 (by rw [hmd]; decide))
      (hFmaOf (Or.inr (Or.inr hmd)))
      (C.hFsmMathBRes g)
      (hAddrMb hmd)
      (by cases Option.some.inj he; dsimp only [fsmEn]; rw [hopN, hke]; split_ifs <;> simp [h10, h01])
      (by cases Option.some.inj he; dsimp only [fsmYn]; rw [hopN, hwy]; split_ifs <;> simp [h10', h01'])
  · -- `.sFsmCh`
    obtain ⟨k0, hk1, hk0, hopW⟩ := fsmCh_oh_op_eq C hmd
    have hopN : cfg.phaseTable[u.st]!.op = opChPubIo + k0.val :=
      gl_ofNat_inj_of_lt hOpOrd (by have := k0.isLt; unfold opChPubIo Goldilocks.order; omega) (hdr.hwOp.symm.trans hopW)
    exact WhirVerRowChip.ch
      ((C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd)
      (hSel0.1 (by rw [hmd]; decide))
      (hSel0.2.1 (by rw [hmd]; decide))
      (C.hFsmChRes g)
      (by
        cases Option.some.inj he
        rw [hopN]
        exact (fsmCh_eN_yN_eq (W g) k0 hk1 hk0).1)
      (by
        cases Option.some.inj he
        rw [hopN]
        exact (fsmCh_eN_yN_eq (W g) k0 hk1 hk0).2)
      (hChRpc hdr hmd k0 hk0 hopN)

/-- **Base Chip + Complete Non-Memory `WhirVerChRpc` Extraction on EVERY FSM Row `g`:**
Given the `addr < cfg.memSize` bounds (discharged by `whirVer_offline_ram_sound` in `WhirVerExtract.lean`),
constructs `WhirVerRowChip` across all 4 FSM chips (`s_FsmMathA`, `s_FsmMathB`, `s_FsmMerkle`, `s_FsmCh`)! -/
theorem whirVer_fsmRow_chip_base {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hValid : cfg.isValid = true) (hPhWf : phaseTableWellFormed cfg.phaseTable)
    (dag : Array DagEntry) (hSsa : DagEntriesSsa dag) (hPushOk : WhirVerDagPushOk W dag)
    (hCfgLen : cfg.dagLen = dag.size)
    (hCfgDig : cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (hNoColl : ¬ BadWhirVerDagHash W dag)
    {g : Fin (2 ^ (m - 2))} {u v : FsmExecVertex} {w : MacroRow Goldilocks}
    (he : whirVerFsmEdge W g = some (u, v, w))
    (hAddrMa : whirVerRowModeOf (W g) = .sFsmMathA → (1 : Goldilocks) - W g 1 2 = 1 →
      (W g 1 18 + W g 1 19 * W g 1 5).toNat < cfg.memSize)
    (hAddrMb : whirVerRowModeOf (W g) = .sFsmMathB → W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17 = 1 →
      (W g 1 18 + (W g 2 14 + W g 2 15 + W g 2 17) * W g 1 4 + W g 2 16 * W g 1 5).toNat < cfg.memSize)
    (hAddrMk : whirVerRowModeOf (W g) = .sFsmMerkle → W g 2 14 + W g 2 15 + W g 2 17 + W g 2 18 = 1 →
      (W g 1 18 + W g 1 19 * W g 1 5).toNat < cfg.memSize)
    (hAddrCh2 : whirVerRowModeOf (W g) = .sFsmCh → fsmChOh (W g) ⟨2, by decide⟩ = 1 →
      (W g 1 18).toNat < cfg.memSize)
    (hAddrCh10 : whirVerRowModeOf (W g) = .sFsmCh → fsmChOh (W g) ⟨10, by decide⟩ = 1 →
      (W g 1 18 + (W g 0 5 + fieldOfNat 256 * W g 0 6)).toNat < cfg.memSize) :
    WhirVerRowChip (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?) cfg
      (packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0))
      (b2TableOfTrace W) (dagRegsOfTrace W dag) u v w :=
  whirVer_fsmRow_chip_core C hValid hPhWf (hop4PubIoMapOpt innerVk claim hop3Vk hop4aVk?)
    (dagRegsOfTrace W dag) he hAddrMa hAddrMb hAddrMk
    (fun hdr hmd _ hk0 hopN =>
      whirVer_fsmCh_rpc_sound C hPhWf dag hSsa hPushOk hCfgLen hCfgDig hNoColl hdr hmd hk0 hopN
        (hAddrCh2 hmd) (hAddrCh10 hmd))

/-- **DAG-Free Per-Row `FsmScalarStep` Extraction (for PCC `DagPushSafe` Soundness):**
Extracts either halting acceptance (`v.st = fsmHaltSentinel ∧ op = opFsmHaltAccept`) OR a genuine
`FsmScalarStep` on ANY FSM row `g`, with ZERO `dag` / `WhirVerDagPushOk` / `BadWhirVerDagHash`
hypotheses! -/
theorem whirVer_fsmRow_scalarStep_noDag {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : WhirVerConfig} {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64}
    (C : WhirVerAirBusCtx m cfg.phaseTable W (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?))
    (hValid : cfg.isValid = true) (hPhWf : phaseTableWellFormed cfg.phaseTable)
    {g : Fin (2 ^ (m - 2))} {u v : FsmExecVertex} {w : MacroRow Goldilocks}
    (he : whirVerFsmEdge W g = some (u, v, w))
    (memCur : Nat → GoldilocksExt5)
    (hAddrMa : whirVerRowModeOf (W g) = .sFsmMathA → (1 : Goldilocks) - W g 1 2 = 1 →
      (W g 1 18 + W g 1 19 * W g 1 5).toNat < cfg.memSize)
    (hAddrMb : whirVerRowModeOf (W g) = .sFsmMathB → W g 2 14 + W g 2 15 + W g 2 16 + W g 2 17 = 1 →
      (W g 1 18 + (W g 2 14 + W g 2 15 + W g 2 17) * W g 1 4 + W g 2 16 * W g 1 5).toNat < cfg.memSize)
    (hAddrMk : whirVerRowModeOf (W g) = .sFsmMerkle → W g 2 14 + W g 2 15 + W g 2 17 + W g 2 18 = 1 →
      (W g 1 18 + W g 1 19 * W g 1 5).toNat < cfg.memSize)
    (hAddrCh2 : whirVerRowModeOf (W g) = .sFsmCh → fsmChOh (W g) ⟨2, by decide⟩ = 1 →
      (W g 1 18).toNat < cfg.memSize)
    (hAddrCh10 : whirVerRowModeOf (W g) = .sFsmCh → fsmChOh (W g) ⟨10, by decide⟩ = 1 →
      (W g 1 18 + (W g 0 5 + fieldOfNat 256 * W g 0 6)).toNat < cfg.memSize)
    (hMemMa : selFsmMathA w = 1 → 1 - w 1 2 = 1 →
      memCur (w 1 18 + w 1 19 * w 1 5).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (hMemMb : selFsmMathB w = 1 → w 2 14 + w 2 15 + w 2 16 + w 2 17 = 1 →
      let isH := w 2 14 + w 2 15
      memCur (w 1 18 + (isH + w 2 17) * w 1 4 + w 2 16 * w 1 5).toNat =
        ⟨isH * w 0 10 + w 2 16 * (w 0 0 + w 2 0) + w 2 17 * w 0 0,
         isH * w 0 11 + w 2 16 * (w 0 1 + w 2 1) + w 2 17 * w 0 1,
         isH * w 0 12 + w 2 16 * (w 0 2 + w 2 2) + w 2 17 * w 0 2,
         isH * w 0 13 + w 2 16 * (w 0 3 + w 2 3) + w 2 17 * w 0 3,
         isH * w 0 14 + w 2 16 * (w 0 4 + w 2 4) + w 2 17 * w 0 4⟩)
    (hMemMk : selFsmMerkle w = 1 → w 2 14 + w 2 15 + w 2 17 + w 2 18 = 1 →
      let isR0 := w 2 14 + w 2 15
      memCur (w 1 18 + w 1 19 * w 1 5).toNat =
        ⟨isR0 * w 0 10 + (w 2 17 + w 2 18) * w 0 5,
         isR0 * w 0 11 + (w 2 17 + w 2 18) * w 0 6,
         isR0 * w 0 12 + (w 2 17 + w 2 18) * w 0 7,
         isR0 * w 0 13 + (w 2 17 + w 2 18) * w 0 8,
         isR0 * w 0 14 + (w 2 17 + w 2 18) * w 0 9⟩)
    (hMemCh : selFsmCh w = 1 → fsmChOh w ⟨10, by decide⟩ = 1 →
      memCur (w 1 18 + (w 0 5 + fieldOfNat 256 * w 0 6)).toNat = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩) :
    (v.st = fsmHaltSentinel ∧ cfg.phaseTable[u.st]!.op = opFsmHaltAccept) ∨
    FsmScalarStep cfg.memSize cfg.phaseTable[u.st]!
      (FsmSnap.ofFsmState
        { step := u.step, st := u.st, idx := u.idx, j := u.j, a0 := u.a0, a1 := u.a1,
          e := u.e, y := u.y, mem := memCur })
      (FsmSnap.ofFsmState
        { step := v.step, st := v.st, idx := v.idx, j := v.j, a0 := v.a0, a1 := v.a1,
          e := v.e, y := v.y, mem := whirVerMemStep u w memCur }) := by
  have hdr := whirVer_fsmRow_header_sound C hValid hPhWf he
  have htblLe := (whirVerConfig_isValid_unpack hValid).2.2.2.2.2.2
  let pubIo : PubIoMap := fun _ => some (W g 0 0, W g 0 1, W g 0 2, W g 0 3)
  let dagRegs : Nat → GoldilocksExt5 := fun _ =>
    if fsmChOh (W g) ⟨11, by decide⟩ == 1 then ⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩
    else ⟨W g 0 0, W g 0 1, W g 0 2, W g 0 3, W g 0 4⟩
  have hchip : WhirVerRowChip pubIo cfg (packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0))
      (b2TableOfTrace W) dagRegs u v w :=
    whirVer_fsmRow_chip_core C hValid hPhWf pubIo dagRegs he hAddrMa hAddrMb hAddrMk
      (fun hdr' hmd k0 hk0 hopN =>
        let h134 := whirVer_fsmCh_rpc134 C hmd
        let h567 := whirVer_fsmCh_rpc567 C hPhWf hdr' hmd hk0 hopN
        { rpc0 := fun _ => rfl
          rpc1 := h134.1
          rpc2 := hAddrCh2 hmd
          rpc3 := h134.2.1
          rpc4 := h134.2.2
          rpc5 := h567.1
          rpc6 := h567.2.1
          rpc7 := h567.2.2
          rpc8 := whirVer_fsmCh_rpc8 C hmd hk0
          rpc9 := whirVer_fsmCh_rpc9 C hPhWf hdr' hmd hk0 hopN
          rpc10 := whirVer_fsmCh_rpc10 C hmd (hAddrCh10 hmd)
          rpc11 := fun h11 => by
            dsimp only [dagRegs]
            rw [h11, beq_self_eq_true (1 : Goldilocks)]; rfl
          rpc12 := fun h12 => by
            have hk12 : k0 = ⟨12, by decide⟩ := by
              by_contra hne; rw [hk0 ⟨12, by decide⟩ (Ne.symm hne)] at h12; exact absurd h12 (by decide)
            have h11 : fsmChOh (W g) ⟨11, by decide⟩ = 0 := hk0 ⟨11, by decide⟩ (by rw [hk12]; decide)
            have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (by decide)
            dsimp only [dagRegs]; rw [h11, h0ne1]; rfl })
  let tape : FsmTape :=
    { packTable := packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0)
      b2Table := b2TableOfTrace W
      dagRegs := dagRegs
      witScalar := fun _ =>
        if selFsmMerkle w == 1 then w 2 19
        else if selFsmCh w == 1 && fsmChOh w ⟨10, by decide⟩ == 1 then w 0 5 + fieldOfNat 256 * w 0 6
        else w 1 12
      invWit := fun _ => ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩
      witSib := fun _ k => w 0 ⟨k.val, by omega⟩ }
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (by decide)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  cases hchip with
  | mathA hsMa hsMk0 hsCh0 hFma hMaR hMaAddr hve hvy =>
    exact Or.inr (fsmScalarStep_of_fsmStep
      (chron_step_mathA (pubIo := pubIo) (tape := tape) hdr rfl hsMa hsMk0 hsCh0 hFma hMaR hMaAddr
        (hMemMa hsMa) hve hvy).2)
  | mathB hsMb hsMa0 hsMk0 hsCh0 hFma hMbR hMbAddr hve hvy =>
    exact Or.inr (fsmScalarStep_of_fsmStep
      (chron_step_mathB (pubIo := pubIo) (tape := tape) htblLe hdr rfl hsMb hsMa0 hsMk0 hsCh0 hFma hMbR hMbAddr
        (hMemMb hsMb) hve hvy).2)
  | merkle hsMk hsMa0 hsCh0 hFma hMkR hMkAddr hMkPack hve_y =>
    rcases chron_step_merkle (pubIo := pubIo) (tape := tape) hdr rfl hsMk hsMa0 hsCh0 hFma hMkR hMkAddr
        (hMemMk hsMk) (by dsimp only [tape]; simp only [hsMk, h1eq1, ↓reduceIte]) rfl hMkPack hve_y with
      ⟨hvSt, hOp, _⟩ | ⟨_, hStep⟩
    · exact Or.inl ⟨hvSt, hOp⟩
    · exact Or.inr (fsmScalarStep_of_fsmStep hStep)
  | ch hsCh hsMa0 hsMk0 hChR hve hvy hRpc =>
    exact Or.inr (fsmScalarStep_of_fsmStep
      (chron_step_ch (pubIo := pubIo) (tape := tape) hdr rfl hsCh hsMa0 hsMk0 hChR (hMemCh hsCh)
        ⟨fun h10 => by dsimp only [tape]; simp only [hsMk0, hsCh, h10, h0ne1, h1eq1, Bool.and_self, Bool.false_eq_true, ↓reduceIte],
         fun h10 => by dsimp only [tape]; simp only [hsMk0, hsCh, h10, h0ne1, h1eq1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]⟩
        (fun _ => rfl) hRpc hve hvy).2)

/-! ## Axiom Audit Fences -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.chron_whirVerAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chron_whirVerAir_sound

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whirVer_fsm_st_lt_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms whirVer_fsm_st_lt_size

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whirVer_fsmRow_chip_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whirVer_fsmRow_chip_base

end Cryptix.CertiWHIR.Exec.TraceExtract
