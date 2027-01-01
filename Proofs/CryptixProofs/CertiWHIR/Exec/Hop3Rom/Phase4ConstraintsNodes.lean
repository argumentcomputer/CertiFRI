import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1ParseCore
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.QuintMulLogup

/-!
# `Hop 3` Phase 4 `constraintsOk` Core: Selectors, Publics, Node DAG Sweep & Zeros Fold

Certifies the first half of `emit_phase4_constraints_ok` in `PROG_VERIFY_BATCH_V7`
(`whir-prover/src/hop3_v7_aggr_air.rs:4668-4956`, PCs `10231..11066`):

1. **Subroutine & Macro Helpers:** `exec_subExt5Pow2` (`sub_ext5_pow2`, `61` instrs),
   `exec_emitExt5AddAbs`, `exec_emitExt5SubAbs`, `exec_emitExt5MulAbs`,
   `exec_emitAssertExt5EqAbs`, and compact straight-line/loop micro-VM lemmas.
2. **Outer Loop Init & Guard (`10231..10245`, `14` instrs):** initializes `pos = 0` (`t[5]`)
   and dispatches `pos == n_act` to `p4_cok_done = 12728`.
3. **Selectors & Lookup Publics (`10245..10579`, `334` instrs):** loads `ci = shard_act_ci[pos]`,
   `k = hdr_log_deg[32*s + pos]`, computes `zeta_pow_n = fieldPowTwo zeta k`,
   `selectorsAt (F := Goldilocks) k zeta` into `t[8..11]`, populates
   `publics[0..20] = lookupPublics (F := Goldilocks) beta gamma accIn accOut`, and initializes
   the node sweep (`node_off`, `node_len`, `i = 0`).
4. **Node DAG Sweep (`10579..10970`, `391` instrs):** sweeps `NODE_META[node_off .. +node_len]`
   across all 10 node tags (`0..9`) into `NODE_H[0..node_len]`, proving exact agreement with
   `Cryptix.CertiFRI.Stark.Graph.sweep`.
5. **Zeros Horner Fold (`10970..11066`, `96` instrs):** folds `ZEROS[zero_off .. +zero_len]`
   with challenge `alpha` into `t[9]`, proving exact equality with
   `(c.graph.constraintValues (c.graph.sweep view)).foldl (fun f v => f * alpha + v) 0`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Subroutine PC Bundle, Framing Predicate & Graph/Matrix Invariants -/

/-- Subroutine addresses called during `emit_phase4_constraints_ok` (`10231..12728`). -/
structure Hop3Phase4CokSubPcs where
  failPc      : Nat
  u32LtBoolPc : Nat
  ext5InvPc   : Nat
  ext5Pow2Pc  : Nat
  quintMulPc  : Nat
  deriving DecidableEq, Repr

/-- Exact production subroutine PCs in `PROG_VERIFY_BATCH_V7` (`romLen = 24872`). -/
def hop3CokProdSubPcs : Hop3Phase4CokSubPcs where
  failPc      := 24868
  u32LtBoolPc := 17823
  ext5InvPc   := 20945
  ext5Pow2Pc  := 20965
  quintMulPc  := 21116

/-- Certified code placement for all subroutines called by `emit_phase4_constraints_ok`. -/
structure Hop3Phase4CokSubsCode (prog : Array VmInstr) (pcs : Hop3Phase4CokSubPcs) : Prop where
  failTrap   : FailTrap prog pcs.failPc
  ltBoolOrd  : pcs.u32LtBoolPc + 21 < Goldilocks.order
  ext5InvOrd : pcs.ext5InvPc + 20 < Goldilocks.order
  ext5PowOrd : pcs.ext5Pow2Pc + 61 < Goldilocks.order
  quintOrd   : pcs.quintMulPc + 197 < Goldilocks.order
  cLtBool    : CodeAt prog pcs.u32LtBoolPc (emitSubH3U32LtBool pcs.u32LtBoolPc)
  cExt5Inv   : CodeAt prog pcs.ext5InvPc (emitSubExt5Inv pcs.failPc)
  cExt5Pow2  : CodeAt prog pcs.ext5Pow2Pc (emitSubExt5Pow2 pcs.ext5Pow2Pc)
  cQuintMul  : CodeAt prog pcs.quintMulPc emitSubQuintMul

/-- Exact `emit_assert_ext5_eq_abs` (`micro_vm.rs:1804-1807`, `15` instrs). -/
def emitAssertExt5EqAbs (addr failPc : Nat) : List VmInstr :=
  emitExt5SubAbs addr ++ emitAssertExt5Zero failPc

@[simp] theorem emitExt5AddAbs_len (a : Nat) : (emitExt5AddAbs a).length = 3 := by
  simp [emitExt5AddAbs, emitSetReg]
@[simp] theorem emitExt5SubAbs_len (a : Nat) : (emitExt5SubAbs a).length = 3 := by
  simp [emitExt5SubAbs, emitSetReg]
@[simp] theorem emitExt5MulAbs_len (a : Nat) : (emitExt5MulAbs a).length = 3 := by
  simp [emitExt5MulAbs, emitSetReg]
@[simp] theorem emitLoadIdx_len (b i : Nat) : (emitLoadIdx b i).length = 6 := by
  simp [emitLoadIdx]
@[simp] theorem emitStoreIdxFrom_len (b i v : Nat) : (emitStoreIdxFrom b i v).length = 11 := by
  simp [emitStoreIdxFrom]
@[simp] theorem emitLoadCm_len (cm ci f : Nat) : (emitLoadCm cm ci f).length = 6 := by
  simp [emitLoadCm]
@[simp] theorem emitAssertExt5EqAbs_len (a f : Nat) : (emitAssertExt5EqAbs a f).length = 15 := by
  simp [emitAssertExt5EqAbs]

/-- Memory addresses guaranteed untouched across the entire `emit_phase4_constraints_ok` pass
(plus `Ram.SP` which is restored to its exact entry value `sp`). Preserves all static tables,
startup tables, FRI params, challenger state, `batCom`, `mat*`, `claimedVals`, and `t[0..5]`. -/
def cokFrame (sp : Nat) (a : Nat) : Prop :=
  a ≠ Ram.SP ∧ a ≠ sp ∧
  a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.ARG2 ∧ a ≠ Ram.RET0 ∧
  ¬ (StdRam.S0 ≤ a ∧ a < StdRam.S0 + 16) ∧
  a ≠ Hop3ProdRam.zetaPowN ∧
  ¬ (Hop3ProdRam.publics ≤ a ∧ a < Hop3ProdRam.friRow) ∧
  ¬ (Hop3ProdRam.t 5 ≤ a ∧ a < Hop3ProdRam.t 20) ∧
  ¬ (Hop3ProdRam.nodeH ≤ a ∧ a < Hop3ProdRam.nodeContrib)

/-- Exact DAG, column-width, public-index, and lookup-node well-formedness enforced by Phase 1
decoding (`Phase1Nodes`, `Phase1Widths`, `Phase1Lookups`). -/
structure CircuitGraphWf (c : Circuit Goldilocks) : Prop where
  nodes_wf : ∀ i (hi : i < c.graph.nodes.size),
    match c.graph.nodes[i]'hi with
    | .const _ => True
    | .var col =>
      match col.source with
      | .preprocessed => col.index < c.preprocessedWidth
      | .main => col.index < c.mainWidth
      | .stage2 => col.index < c.stage2Width
    | .pub idx => idx < 20
    | .isFirstRow | .isLastRow | .isTransition => True
    | .add a b | .sub a b | .mul a b => a < i ∧ b < i
    | .neg a => a < i
  lookups_wf : ∀ j (hj : j < c.graph.lookups.size),
    let l := c.graph.lookups[j]'hj
    l.multiplicity < c.graph.nodes.size ∧
    ∀ k (hk : k < l.args.size), l.args[k]'hk < c.graph.nodes.size

/-- Opened-matrix RAM invariant for active position `pos` established by Phase 4 batches 0–3
(`p4_b0_loop`, `p4_b1_loop`, `p4_b2_loop`, `p4_b3_loop`). -/
structure CircuitOpenedRamInv (mem : Nat → GoldilocksExt5) (pos : Nat)
    (c : Circuit Goldilocks) (hasPrep : Bool)
    (prepRows s1Rows s2Rows : Array (Array GoldilocksExt5))
    (qRow : Array GoldilocksExt5) : Prop where
  s1_mat : ∃ m < Hop3ProdRam.maxMats,
    mem (Hop3ProdRam.actS1Mat + pos) = GoldilocksExt5.embed (Goldilocks.ofNat m) ∧
    mem (Hop3ProdRam.matW + m) = GoldilocksExt5.embed (Goldilocks.ofNat c.mainWidth) ∧
    ∃ off : Nat, off + 2 * c.mainWidth ≤ Hop3ProdRam.maxClaimed ∧
      mem (Hop3ProdRam.matClOff + m) = GoldilocksExt5.embed (Goldilocks.ofNat off) ∧
      ∀ r < 2, ∀ col < c.mainWidth,
        mem (Hop3ProdRam.claimedVals + off + r * c.mainWidth + col) =
          (s1Rows.getD r #[]).getD col 0
  s2_mat : ∃ m < Hop3ProdRam.maxMats,
    mem (Hop3ProdRam.actS2Mat + pos) = GoldilocksExt5.embed (Goldilocks.ofNat m) ∧
    mem (Hop3ProdRam.matW + m) = GoldilocksExt5.embed (Goldilocks.ofNat c.stage2Width) ∧
    ∃ off : Nat, off + 2 * c.stage2Width ≤ Hop3ProdRam.maxClaimed ∧
      mem (Hop3ProdRam.matClOff + m) = GoldilocksExt5.embed (Goldilocks.ofNat off) ∧
      ∀ r < 2, ∀ col < c.stage2Width,
        mem (Hop3ProdRam.claimedVals + off + r * c.stage2Width + col) =
          (s2Rows.getD r #[]).getD col 0
  q_mat : ∃ m < Hop3ProdRam.maxMats,
    mem (Hop3ProdRam.actQMat + pos) = GoldilocksExt5.embed (Goldilocks.ofNat m) ∧
    ∃ off : Nat, off + c.quotientDegree * 5 ≤ Hop3ProdRam.maxClaimed ∧
      mem (Hop3ProdRam.matClOff + m) = GoldilocksExt5.embed (Goldilocks.ofNat off) ∧
      ∀ col < c.quotientDegree * 5,
        mem (Hop3ProdRam.claimedVals + off + col) = qRow.getD col 0
  prep_mat : hasPrep = true →
    ∃ m < Hop3ProdRam.maxMats,
      mem (Hop3ProdRam.actPrepMat + pos) = GoldilocksExt5.embed (Goldilocks.ofNat m) ∧
      mem (Hop3ProdRam.matW + m) = GoldilocksExt5.embed (Goldilocks.ofNat c.preprocessedWidth) ∧
      ∃ off : Nat, off + 2 * c.preprocessedWidth ≤ Hop3ProdRam.maxClaimed ∧
        mem (Hop3ProdRam.matClOff + m) = GoldilocksExt5.embed (Goldilocks.ofNat off) ∧
        ∀ r < 2, ∀ col < c.preprocessedWidth,
          mem (Hop3ProdRam.claimedVals + off + r * c.preprocessedWidth + col) =
            (prepRows.getD r #[]).getD col 0

theorem CircuitOpenedRamInv.congr {m1 m2 : Nat → GoldilocksExt5} {pos : Nat}
    {c : Circuit Goldilocks} {hasPrep : Bool}
    {prepRows s1Rows s2Rows : Array (Array GoldilocksExt5)} {qRow : Array GoldilocksExt5}
    (hpos : pos < Hop3ProdRam.maxCirc)
    (h : CircuitOpenedRamInv m1 pos c hasPrep prepRows s1Rows s2Rows qRow)
    (heq : ∀ a, Hop3ProdRam.actS1Mat ≤ a → a < Hop3ProdRam.claimedVals + Hop3ProdRam.maxClaimed →
      m2 a = m1 a) :
    CircuitOpenedRamInv m2 pos c hasPrep prepRows s1Rows s2Rows qRow := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm, h1, h2, off, hoff, h3, h4⟩ := h.s1_mat
    refine ⟨m, hm,
      (heq _ (by unfold Hop3ProdRam.actS1Mat; omega)
        (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed Hop3ProdRam.maxCirc at *; omega)).trans h1,
      (heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.matW; omega)
        (by unfold Hop3ProdRam.matW Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed Hop3ProdRam.maxMats at *; omega)).trans h2,
      off, hoff,
      (heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.matClOff; omega)
        (by unfold Hop3ProdRam.matClOff Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed Hop3ProdRam.maxMats at *; omega)).trans h3,
      fun r hr col hcol => ?_⟩
    have hrw : r * c.mainWidth + col < 2 * c.mainWidth := by
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> omega
    rw [heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.claimedVals; omega)
      (by unfold Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed at *; omega)]
    exact h4 r hr col hcol
  · obtain ⟨m, hm, h1, h2, off, hoff, h3, h4⟩ := h.s2_mat
    refine ⟨m, hm,
      (heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.actS2Mat; omega)
        (by unfold Hop3ProdRam.actS2Mat Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed Hop3ProdRam.maxCirc at *; omega)).trans h1,
      (heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.matW; omega)
        (by unfold Hop3ProdRam.matW Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed Hop3ProdRam.maxMats at *; omega)).trans h2,
      off, hoff,
      (heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.matClOff; omega)
        (by unfold Hop3ProdRam.matClOff Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed Hop3ProdRam.maxMats at *; omega)).trans h3,
      fun r hr col hcol => ?_⟩
    have hrw : r * c.stage2Width + col < 2 * c.stage2Width := by
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> omega
    rw [heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.claimedVals; omega)
      (by unfold Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed at *; omega)]
    exact h4 r hr col hcol
  · obtain ⟨m, hm, h1, off, hoff, h3, h4⟩ := h.q_mat
    refine ⟨m, hm,
      (heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.actQMat; omega)
        (by unfold Hop3ProdRam.actQMat Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed Hop3ProdRam.maxCirc at *; omega)).trans h1,
      off, hoff,
      (heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.matClOff; omega)
        (by unfold Hop3ProdRam.matClOff Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed Hop3ProdRam.maxMats at *; omega)).trans h3,
      fun col hcol => ?_⟩
    rw [heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.claimedVals; omega)
      (by unfold Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed at *; omega)]
    exact h4 col hcol
  · intro hp
    obtain ⟨m, hm, h1, h2, off, hoff, h3, h4⟩ := h.prep_mat hp
    refine ⟨m, hm,
      (heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.actPrepMat; omega)
        (by unfold Hop3ProdRam.actPrepMat Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed Hop3ProdRam.maxCirc at *; omega)).trans h1,
      (heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.matW; omega)
        (by unfold Hop3ProdRam.matW Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed Hop3ProdRam.maxMats at *; omega)).trans h2,
      off, hoff,
      (heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.matClOff; omega)
        (by unfold Hop3ProdRam.matClOff Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed Hop3ProdRam.maxMats at *; omega)).trans h3,
      fun r hr col hcol => ?_⟩
    have hrw : r * c.preprocessedWidth + col < 2 * c.preprocessedWidth := by
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> omega
    rw [heq _ (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.claimedVals; omega)
      (by unfold Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed at *; omega)]
    exact h4 r hr col hcol

/-! ## 2. Pure Algebraic Bridges (`Ext5`, `lookupPublics`, `Graph.sweep`, `constraintValues`) -/

theorem cok_ext5_mul_comm (a b : GoldilocksExt5) : a.mul b = b.mul a :=
  toModel_injective (by
    change (a * b).toModel = (b * a).toModel
    rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_mul]; ring)

theorem cok_ext5_add_comm (a b : GoldilocksExt5) : a.add b = b.add a :=
  toModel_injective (by
    change (a + b).toModel = (b + a).toModel
    rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_add]; ring)

theorem cok_ext5_zero_sub_eq_neg (a : GoldilocksExt5) :
    GoldilocksExt5.zero.sub a = GoldilocksExt5.neg a :=
  toModel_injective (by
    change (0 - a).toModel = (-a).toModel
    rw [GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_neg]
    change (0 : Fp5Model) - a.toModel = -a.toModel
    ring)

theorem cok_fieldPowTwo_sq {F : Type} [FieldOps F] (x : F) (k : Nat) :
    fieldPowTwo (x * x) k = fieldPowTwo x (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fieldPowTwo, ih]; rfl

theorem cok_lookupPublics_size (beta gamma acc nextAcc : GoldilocksExt5) :
    (lookupPublics (F := Goldilocks) beta gamma acc nextAcc).size = 20 := by
  simp [lookupPublics, ExtensionOps.toBasis, GoldilocksExt5.toBasis]

theorem cok_lookupPublics_getD_beta (beta gamma acc nextAcc : GoldilocksExt5) (j : Fin 5) :
    (lookupPublics (F := Goldilocks) beta gamma acc nextAcc).getD j.val 0 =
      GoldilocksExt5.embed (ext5GetLimb beta j.val) := by
  fin_cases j <;> rfl

theorem cok_lookupPublics_getD_gamma (beta gamma acc nextAcc : GoldilocksExt5) (j : Fin 5) :
    (lookupPublics (F := Goldilocks) beta gamma acc nextAcc).getD (5 + j.val) 0 =
      GoldilocksExt5.embed (ext5GetLimb gamma j.val) := by
  fin_cases j <;> rfl

theorem cok_lookupPublics_getD_acc (beta gamma acc nextAcc : GoldilocksExt5) (j : Fin 5) :
    (lookupPublics (F := Goldilocks) beta gamma acc nextAcc).getD (10 + j.val) 0 =
      GoldilocksExt5.embed (ext5GetLimb acc j.val) := by
  fin_cases j <;> rfl

theorem cok_lookupPublics_getD_nextAcc (beta gamma acc nextAcc : GoldilocksExt5) (j : Fin 5) :
    (lookupPublics (F := Goldilocks) beta gamma acc nextAcc).getD (15 + j.val) 0 =
      GoldilocksExt5.embed (ext5GetLimb nextAcc j.val) := by
  fin_cases j <;> rfl

/-- Prefix of `Graph.sweep` after evaluating the first `n` nodes. -/
def sweepPrefix (nodes : Array (Node Goldilocks)) (v : RowValues GoldilocksExt5) :
    Nat → Array GoldilocksExt5
  | 0 => #[]
  | n + 1 =>
    let prev := sweepPrefix nodes v n
    prev.push (evalNode (F := Goldilocks) v prev (nodes.getD n (.const Goldilocks.zero)))

theorem sweepPrefix_size (nodes : Array (Node Goldilocks)) (v : RowValues GoldilocksExt5) (n : Nat) :
    (sweepPrefix nodes v n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sweepPrefix, ih]

theorem sweepPrefix_getD_lt (nodes : Array (Node Goldilocks)) (v : RowValues GoldilocksExt5)
    {j n : Nat} (hj : j < n) :
    (sweepPrefix nodes v (n + 1)).getD j 0 = (sweepPrefix nodes v n).getD j 0 := by
  have hsz : (sweepPrefix nodes v n).size = n := sweepPrefix_size nodes v n
  have hjSz : j < (sweepPrefix nodes v n).size := by omega
  have h1 : (sweepPrefix nodes v (n + 1)).getD j 0 =
      ((sweepPrefix nodes v n).push (evalNode (F := Goldilocks) v (sweepPrefix nodes v n)
        (nodes.getD n (.const Goldilocks.zero))))[j]'(by simp [hsz]; omega) := by
    simp [sweepPrefix, Array.getD, hsz, show j < n + 1 by omega]
  have h2 : (sweepPrefix nodes v n).getD j 0 = (sweepPrefix nodes v n)[j]'hjSz := by
    simp [Array.getD, hjSz]
  rw [h1, h2, Array.getElem_push_lt hjSz]

theorem sweepPrefix_getD_last (nodes : Array (Node Goldilocks)) (v : RowValues GoldilocksExt5)
    (n : Nat) :
    (sweepPrefix nodes v (n + 1)).getD n 0 =
      evalNode (F := Goldilocks) v (sweepPrefix nodes v n)
        (nodes.getD n (.const Goldilocks.zero)) := by
  have hsz : (sweepPrefix nodes v n).size = n := sweepPrefix_size nodes v n
  have h1 : (sweepPrefix nodes v (n + 1)).getD n 0 =
      ((sweepPrefix nodes v n).push (evalNode (F := Goldilocks) v (sweepPrefix nodes v n)
        (nodes.getD n (.const Goldilocks.zero))))[(sweepPrefix nodes v n).size]'(by simp) := by
    simp [sweepPrefix, Array.getD, hsz]
  rw [h1, Array.getElem_push_eq]

theorem graph_sweep_eq_sweepPrefix (g : Graph Goldilocks) (v : RowValues GoldilocksExt5) :
    g.sweep v = sweepPrefix g.nodes v g.nodes.size := by
  have hpref : ∀ n ≤ g.nodes.size,
      (g.nodes.toList.take n).foldl (fun buf nd => buf.push (evalNode (F := Goldilocks) v buf nd))
        (Array.mkEmpty g.nodes.size) = sweepPrefix g.nodes v n := by
    intro n hn
    induction n with
    | zero =>
      apply Array.ext
      · simp [sweepPrefix]
      · intro i hi _; simp at hi
    | succ n ih =>
      have htk : g.nodes.toList.take (n + 1) =
          g.nodes.toList.take n ++ [g.nodes[n]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; rfl
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hnd : g.nodes.getD n (.const Goldilocks.zero) = g.nodes[n]'(by omega) := by
        simp [Array.getD, show n < g.nodes.size by omega]
      rw [sweepPrefix, hnd]
  unfold Graph.sweep
  rw [← Array.foldl_toList]
  have htake := hpref g.nodes.size (le_refl _)
  rw [List.take_of_length_le (by simp)] at htake
  exact htake

/-- Prefix Horner fold of `zeros[0..n]` in challenge `alpha`. -/
def zerosFoldPrefix (zeros : Array Nat) (buf : Array GoldilocksExt5)
    (alpha : GoldilocksExt5) : Nat → GoldilocksExt5
  | 0 => GoldilocksExt5.zero
  | n + 1 =>
    zerosFoldPrefix zeros buf alpha n * alpha + buf.getD (zeros.getD n 0) 0

theorem constraintValues_foldl_eq (g : Graph Goldilocks) (buf : Array GoldilocksExt5)
    (alpha : GoldilocksExt5) :
    (g.constraintValues buf).foldl (fun acc v => acc * alpha + v) 0 =
      zerosFoldPrefix g.zeros buf alpha g.zeros.size := by
  have hpref : ∀ n ≤ g.zeros.size,
      ((g.constraintValues buf).toList.take n).foldl (fun acc v => acc * alpha + v) 0 =
        zerosFoldPrefix g.zeros buf alpha n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hsz : (g.constraintValues buf).size = g.zeros.size := by
        simp [Graph.constraintValues]
      have htk : (g.constraintValues buf).toList.take (n + 1) =
          (g.constraintValues buf).toList.take n ++
            [(g.constraintValues buf)[n]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by simp [hsz]; omega)]; rfl
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hgd : g.zeros.getD n 0 = g.zeros[n]'(by omega) := by
        simp [Array.getD, show n < g.zeros.size by omega]
      rw [zerosFoldPrefix, hgd]; simp [Graph.constraintValues]
  rw [← Array.foldl_toList]
  have h := hpref g.zeros.size (le_refl _)
  have hsz : (g.constraintValues buf).size = g.zeros.size := by simp [Graph.constraintValues]
  rw [List.take_of_length_le (by simp [hsz])] at h
  exact h

/-! ## 3. Reusable Certified Micro-VM Macro & `sub_ext5_pow2` Hoare Rules -/

section CokMicroHelpers

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

theorem cok_lt_ord {n : Nat} (h : n < 65536) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

theorem cok_add0_toNat {a : Nat} (ha : a < Goldilocks.order) :
    ((Goldilocks.ofNat a).add (Goldilocks.ofNat 0)).toNat = a := by
  rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt ha]

theorem exec_emitExt5AddAbs {pc addr : Nat} (hord : addr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitExt5AddAbs addr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 3) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 3, pc := pc + 3,
        r0 := Goldilocks.ofNat addr, r1 := Goldilocks.ofNat addr,
        e := st0.e.add (st0.mem addr) }) := by
  have h0 := exec_emitSetReg_ne0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (dst := 1) (val := addr) (by decide) (by decide) (codeAt_append_left hcode)
  have h1 := exec_ext5AddMem (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (off := 0) (by simpa [emitSetReg] using codeAt_head (codeAt_append_right hcode))
  exact execLeadsP_trans_S h0 (fun _ _ _ _ => trivial) h1.toS fun st0 st1 st2 _ hq0 hq1 => by
    subst hq0; rcases hq1 with ⟨_, hst2⟩
    simpa [VmState.setReg, cok_add0_toNat hord] using hst2

theorem exec_emitExt5SubAbs {pc addr : Nat} (hord : addr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitExt5SubAbs addr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 3) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 3, pc := pc + 3,
        r0 := Goldilocks.ofNat addr, r1 := Goldilocks.ofNat addr,
        e := st0.e.sub (st0.mem addr) }) := by
  have h0 := exec_emitSetReg_ne0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (dst := 1) (val := addr) (by decide) (by decide) (codeAt_append_left hcode)
  have h1 := exec_ext5SubMem (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (off := 0) (by simpa [emitSetReg] using codeAt_head (codeAt_append_right hcode))
  exact execLeadsP_trans_S h0 (fun _ _ _ _ => trivial) h1.toS fun st0 st1 st2 _ hq0 hq1 => by
    subst hq0; rcases hq1 with ⟨_, hst2⟩
    simpa [VmState.setReg, cok_add0_toNat hord] using hst2

theorem exec_emitExt5MulAbs {pc addr : Nat} (hord : addr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitExt5MulAbs addr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 3) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 3, pc := pc + 3,
        r0 := Goldilocks.ofNat addr, r1 := Goldilocks.ofNat addr,
        e := st0.e.mul (st0.mem addr) }) := by
  have h0 := exec_emitSetReg_ne0 (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (dst := 1) (val := addr) (by decide) (by decide) (codeAt_append_left hcode)
  have h1 := exec_ext5MulMem (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (off := 0) (by simpa [emitSetReg] using codeAt_head (codeAt_append_right hcode))
  exact execLeadsP_trans_S h0 (fun _ _ _ _ => trivial) h1.toS fun st0 st1 st2 _ hq0 hq1 => by
    subst hq0; rcases hq1 with ⟨_, hst2⟩
    simpa [VmState.setReg, cok_add0_toNat hord] using hst2

theorem exec_emitAssertExt5EqAbs {pc addr failPc : Nat}
    (hord : addr < Goldilocks.order) (hf : FailTrap prog failPc)
    (hcode : CodeAt prog pc (emitAssertExt5EqAbs addr failPc)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 15) (fun _ => True)
      (fun st0 st1 => st0.e = st0.mem addr ∧ st1.mem = st0.mem) := by
  obtain ⟨hsub, haz⟩ := codeAt_split hcode (n := 3) (emitExt5SubAbs_len _)
  intro fuel st0 hpc _ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitExt5SubAbs hord hsub fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨he0, hm2, _, _⟩, hrun2⟩ :=
    exec_emitAssertExt5Zero hf haz f1 st1 hpc1 trivial hrun1
  have heq : st0.e = st0.mem addr := by
    rw [hq1] at he0
    dsimp only at he0
    apply toModel_injective
    have hm : (st0.e - st0.mem addr).toModel = (0 : Fp5Model) := congrArg GoldilocksExt5.toModel he0
    rw [GoldilocksExt5.toModel_sub] at hm
    exact sub_eq_zero.mp hm
  exact ⟨f2, st2, by omega, by omega, by omega, ⟨heq, by rw [hm2, hq1]⟩, hrun2⟩

theorem exec_copyAbs {pc src dst : Nat}
    (hsrc : src < Goldilocks.order) (hdst : dst < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadAbs src ++ emitStoreAbs dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 6) (fun _ => True)
      (fun st0 st1 => st1.mem = memWrite st0.mem dst (st0.mem src) ∧
        st1.e = st0.mem src) := by
  obtain ⟨hc0, hc1⟩ := codeAt_split hcode (n := 3) (emitLoadAbs_len _)
  intro fuel st0 hpc _ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitLoadAbs hsrc hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_emitStoreAbs hdst hc1 f1 st1 hpc1 trivial hrun1
  exact ⟨f2, st2, by omega, by omega, by omega, ⟨by rw [hq2, hq1], by rw [hq2, hq1]⟩, hrun2⟩

theorem exec_copyR0Abs {pc src dst : Nat}
    (hsrc : src < Goldilocks.order) (hdst : dst < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadAbs src ++ emitStoreR0Abs dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 8) (fun _ => True)
      (fun st0 st1 => st1.mem = memWrite st0.mem dst (GoldilocksExt5.embed (st0.mem src).c0) ∧
        st1.r0 = (st0.mem src).c0) := by
  obtain ⟨hc0, hc1⟩ := codeAt_split hcode (n := 3) (emitLoadAbs_len _)
  intro fuel st0 hpc _ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitLoadAbs hsrc hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_emitStoreR0Abs hdst hc1 f1 st1 hpc1 trivial hrun1
  exact ⟨f2, st2, by omega, by omega, by omega, ⟨by rw [hq2, hq1], by rw [hq2, hq1]⟩, hrun2⟩

theorem exec_moviStoreR0Abs {pc val dst : Nat}
    (hdst : dst < Goldilocks.order)
    (hcode : CodeAt prog pc ([insMoviNat val] ++ emitStoreR0Abs dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 6) (fun _ => True)
      (fun st0 st1 => st1.mem = memWrite st0.mem dst (GoldilocksExt5.embed (Goldilocks.ofNat val)) ∧
        st1.r0 = Goldilocks.ofNat val) := by
  obtain ⟨hc0, hc1⟩ := codeAt_split hcode (n := 1) rfl
  intro fuel st0 hpc _ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_moviNat val (codeAt_head hc0) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_emitStoreR0Abs hdst hc1 f1 st1 hpc1 trivial hrun1
  exact ⟨f2, st2, by omega, by omega, by omega, ⟨by rw [hq2, hq1], by rw [hq2, hq1]⟩, hrun2⟩

theorem exec_moviExt5StoreAbs {pc val dst : Nat}
    (hdst : dst < Goldilocks.order)
    (hcode : CodeAt prog pc ([insMoviNat val, insExt5FromR0] ++ emitStoreAbs dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 5) (fun _ => True)
      (fun st0 st1 => st1.mem = memWrite st0.mem dst (GoldilocksExt5.embed (Goldilocks.ofNat val))) := by
  obtain ⟨hc0, hc1⟩ := codeAt_split hcode (n := 2) rfl
  intro fuel st0 hpc _ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_moviNat val (codeAt_head hc0) fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hc0)) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_emitStoreAbs hdst hc1 f2 st2 (by omega) trivial hrun2
  exact ⟨f3, st3, by omega, by omega, by omega, by rw [hq3, hq2, hq1], hrun3⟩

theorem exec_loadIdxStoreR0Abs {pc base idxAddr dst : Nat}
    (hidx : idxAddr < Goldilocks.order) (hdst : dst < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadIdx base idxAddr ++ emitStoreR0Abs dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 11)
      (fun st => (st.mem idxAddr).c0.toNat + base < Goldilocks.order)
      (fun st0 st1 =>
        let addr := (st0.mem idxAddr).c0.toNat + base
        st1.mem = memWrite st0.mem dst (GoldilocksExt5.embed (st0.mem addr).c0)) := by
  obtain ⟨hc0, hc1⟩ := codeAt_split hcode (n := 6) (emitLoadIdx_len _ _)
  intro fuel st0 hpc hOrd hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, _, hr0, hm1, _, _⟩, hrun1⟩ :=
    exec_emitLoadIdx hidx hc0 fuel st0 hpc hOrd hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_emitStoreR0Abs hdst hc1 f1 st1 hpc1 trivial hrun1
  exact ⟨f2, st2, by omega, by omega, by omega, by rw [hq2, hr0, hm1], hrun2⟩

theorem exec_loadIdxStoreAbs {pc base idxAddr dst : Nat}
    (hidx : idxAddr < Goldilocks.order) (hdst : dst < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadIdx base idxAddr ++ emitStoreAbs dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 9)
      (fun st => (st.mem idxAddr).c0.toNat + base < Goldilocks.order)
      (fun st0 st1 =>
        let addr := (st0.mem idxAddr).c0.toNat + base
        st1.mem = memWrite st0.mem dst (st0.mem addr)) := by
  obtain ⟨hc0, hc1⟩ := codeAt_split hcode (n := 6) (emitLoadIdx_len _ _)
  intro fuel st0 hpc hOrd hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, he, _, hm1, _, _⟩, hrun1⟩ :=
    exec_emitLoadIdx hidx hc0 fuel st0 hpc hOrd hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_emitStoreAbs hdst hc1 f1 st1 hpc1 trivial hrun1
  exact ⟨f2, st2, by omega, by omega, by omega, by rw [hq2, he, hm1], hrun2⟩

theorem exec_loadCmStoreR0Abs {pc cmBase ciAddr field dst : Nat}
    (hci : ciAddr < Goldilocks.order) (hdst : dst < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadCm cmBase ciAddr field ++ emitStoreR0Abs dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 11)
      (fun st => 16 * (st.mem ciAddr).c0.toNat + (cmBase + field) < Goldilocks.order)
      (fun st0 st1 =>
        let addr := 16 * (st0.mem ciAddr).c0.toNat + (cmBase + field)
        st1.mem = memWrite st0.mem dst (GoldilocksExt5.embed (st0.mem addr).c0)) := by
  obtain ⟨hc0, hc1⟩ := codeAt_split hcode (n := 6) (emitLoadCm_len _ _ _)
  intro fuel st0 hpc hOrd hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨_, _, hr0, hm1, _, _⟩, hrun1⟩ :=
    exec_emitLoadCm hci hc0 fuel st0 hpc hOrd hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_emitStoreR0Abs hdst hc1 f1 st1 hpc1 trivial hrun1
  exact ⟨f2, st2, by omega, by omega, by omega, by rw [hq2, hr0, hm1], hrun2⟩

theorem exec_addAddrStoreR0Abs {pc aAddr bAddr dst : Nat}
    (ha : aAddr < Goldilocks.order) (hb : bAddr < Goldilocks.order) (hdst : dst < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadAbs aAddr ++ [insMovFromR0 2] ++ emitLoadAbs bAddr ++
      [insAddR 2] ++ emitStoreR0Abs dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 13) (fun _ => True)
      (fun st0 st1 =>
        st1.mem = memWrite st0.mem dst
          (GoldilocksExt5.embed ((st0.mem bAddr).c0.add (st0.mem aAddr).c0))) := by
  have hR : CodeAt prog pc (emitLoadAbs aAddr ++ ([insMovFromR0 2] ++
      (emitLoadAbs bAddr ++ ([insAddR 2] ++ emitStoreR0Abs dst)))) := by
    simpa only [List.append_assoc] using hcode
  obtain ⟨hc0, r1⟩ := codeAt_split hR (n := 3) (emitLoadAbs_len _)
  obtain ⟨hc1, r2⟩ := codeAt_split r1 (n := 1) rfl
  obtain ⟨hc2, r3⟩ := codeAt_split (codeAt_reidx (pc + 4) r2 (by omega)) (n := 3) (emitLoadAbs_len _)
  obtain ⟨hc3, hc4⟩ := codeAt_split (codeAt_reidx (pc + 7) r3 (by omega)) (n := 1) rfl
  intro fuel st0 hpc _ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitLoadAbs ha hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movFromR0 2 (by decide) (codeAt_head hc1) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_emitLoadAbs hb hc2 f2 st2 (by omega) trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_addR 2 (by decide) (codeAt_head hc3) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_emitStoreR0Abs hdst hc4 f4 st4 hpc4 trivial hrun4
  exact ⟨f5, st5, by omega, by omega, by omega,
    by rw [hq5, hq4, hq3, hq2, hq1]; simp [VmState.setReg, VmState.getReg], hrun5⟩

theorem exec_incAddrJmp {pc idxAddr target : Nat}
    (hidx : idxAddr < Goldilocks.order) (htgt : target < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadAbs idxAddr ++ [insAddi 1] ++ emitStoreR0Abs idxAddr ++ [insJmp target])) :
    ExecLeadsP prog pubIo memSize tape pc target (fun _ => True)
      (fun st0 st1 =>
        st1.mem = memWrite st0.mem idxAddr
          (GoldilocksExt5.embed ((st0.mem idxAddr).c0.add (Goldilocks.ofNat 1)))) := by
  have hR : CodeAt prog pc (emitLoadAbs idxAddr ++ ([insAddi 1] ++ (emitStoreR0Abs idxAddr ++ [insJmp target]))) := by
    simpa only [List.append_assoc] using hcode
  obtain ⟨hc0, r1⟩ := codeAt_split hR (n := 3) (emitLoadAbs_len _)
  obtain ⟨hc1, r2⟩ := codeAt_split r1 (n := 1) rfl
  obtain ⟨hc2, hc3⟩ := codeAt_split (codeAt_reidx (pc + 4) r2 (by omega)) (n := 5) (emitStoreR0Abs_len _)
  intro fuel st0 hpc _ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitLoadAbs hidx hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_addi 1 (codeAt_head hc1) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_emitStoreR0Abs hidx hc2 f2 st2 (by omega) trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_jmp htgt (codeAt_head hc3) f3 st3 hpc3 trivial hrun3
  exact ⟨f4, st4, by omega, by omega, hpc4, by rw [hq4, hq3, hq2, hq1], hrun4⟩

theorem exec_guardBeq {pc limAddr idxAddr exitPc : Nat}
    (hlim : limAddr < Goldilocks.order) (hidx : idxAddr < Goldilocks.order)
    (hexit : exitPc < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadAbs limAddr ++ [insMovFromR0 2] ++ emitLoadAbs idxAddr ++ [insBeq 2 exitPc]))
    {fuel : Nat} {st0 : VmState} (hpc : st0.pc = pc)
    (hrun : runMicroVmFuel prog pubIo memSize tape fuel st0 = some true) :
    ∃ (f' : Nat) (st' : VmState),
      f' < fuel ∧ st0.step < st'.step ∧
      st'.mem = st0.mem ∧
      runMicroVmFuel prog pubIo memSize tape f' st' = some true ∧
      (((st0.mem idxAddr).c0 = (st0.mem limAddr).c0 ∧ st'.pc = exitPc) ∨
       ((st0.mem idxAddr).c0 ≠ (st0.mem limAddr).c0 ∧ st'.pc = pc + 8)) := by
  have hR : CodeAt prog pc (emitLoadAbs limAddr ++ ([insMovFromR0 2] ++ (emitLoadAbs idxAddr ++ [insBeq 2 exitPc]))) := by
    simpa only [List.append_assoc] using hcode
  obtain ⟨hc0, r1⟩ := codeAt_split hR (n := 3) (emitLoadAbs_len _)
  obtain ⟨hc1, r2⟩ := codeAt_split r1 (n := 1) rfl
  obtain ⟨hc2, hc3⟩ := codeAt_split (codeAt_reidx (pc + 4) r2 (by omega)) (n := 3) (emitLoadAbs_len _)
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitLoadAbs hlim hc0 fuel st0 hpc trivial hrun
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_movFromR0 2 (by decide) (codeAt_head hc1) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_emitLoadAbs hidx hc2 f2 st2 (by omega) trivial hrun2
  have hs3 : st3.r0 = (st0.mem idxAddr).c0 ∧ st3.r2 = (st0.mem limAddr).c0 ∧ st3.mem = st0.mem := by
    rw [hq3, hq2, hq1]; simp [VmState.setReg]
  obtain ⟨f4, st4, hf4, hs4, hrun4, hbr⟩ :=
    exec_beq_split (rs := 2) (by decide) hexit (codeAt_head hc3) hpc3 hrun3
  rcases hbr with ⟨heq, hst4⟩ | ⟨hne, hst4⟩
  · rw [hs3.1, VmState.getReg, hs3.2.1] at heq
    exact ⟨f4, st4, by omega, by omega, by rw [hst4, hs3.2.2], hrun4, Or.inl ⟨heq, by rw [hst4]⟩⟩
  · rw [hs3.1, VmState.getReg, hs3.2.1] at hne
    exact ⟨f4, st4, by omega, by omega, by rw [hst4, hs3.2.2], hrun4, Or.inr ⟨hne, by rw [hst4]⟩⟩

theorem exec_unpackLimbTo {pc src limb dst : Nat}
    (hsrc : src < Goldilocks.order) (hl : limb < 5) (hdst : dst < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadAbs src ++ [insExt5GetLimb limb] ++ emitStoreR0Abs dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 9) (fun _ => True)
      (fun st0 st1 =>
        st1.mem = memWrite st0.mem dst (GoldilocksExt5.embed (ext5GetLimb (st0.mem src) limb))) := by
  have hR : CodeAt prog pc (emitLoadAbs src ++ ([insExt5GetLimb limb] ++ emitStoreR0Abs dst)) := by
    simpa only [List.append_assoc] using hcode
  obtain ⟨hc0, r1⟩ := codeAt_split hR (n := 3) (emitLoadAbs_len _)
  obtain ⟨hc1, hc2⟩ := codeAt_split r1 (n := 1) rfl
  intro fuel st0 hpc _ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitLoadAbs hsrc hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_ext5GetLimb limb hl (codeAt_head hc1) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_emitStoreR0Abs hdst hc2 f2 st2 (by omega) trivial hrun2
  exact ⟨f3, st3, by omega, by omega, by omega, by rw [hq3, hq2, hq1], hrun3⟩

theorem exec_hornerStep {pc accAddr mulAddr addAddr : Nat}
    (hacc : accAddr < Goldilocks.order) (hmul : mulAddr < Goldilocks.order)
    (hadd : addAddr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitLoadAbs accAddr ++ emitExt5MulAbs mulAddr ++
      emitExt5AddAbs addAddr ++ emitStoreAbs accAddr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 12) (fun _ => True)
      (fun st0 st1 =>
        st1.mem = memWrite st0.mem accAddr
          ((st0.mem accAddr).mul (st0.mem mulAddr) |>.add (st0.mem addAddr))) := by
  have hR : CodeAt prog pc (emitLoadAbs accAddr ++ (emitExt5MulAbs mulAddr ++
      (emitExt5AddAbs addAddr ++ emitStoreAbs accAddr))) := by
    simpa only [List.append_assoc] using hcode
  obtain ⟨hc0, r1⟩ := codeAt_split hR (n := 3) (emitLoadAbs_len _)
  obtain ⟨hc1, r2⟩ := codeAt_split r1 (n := 3) (emitExt5MulAbs_len _)
  obtain ⟨hc2, hc3⟩ := codeAt_split (codeAt_reidx (pc + 6) r2 (by omega)) (n := 3) (emitExt5AddAbs_len _)
  intro fuel st0 hpc _ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitLoadAbs hacc hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_emitExt5MulAbs hmul hc1 f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_emitExt5AddAbs hadd hc2 f2 st2 (by omega) trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_emitStoreAbs hacc hc3 f3 st3 (by omega) trivial hrun3
  exact ⟨f4, st4, by omega, by omega, by omega, by rw [hq4, hq3, hq2, hq1], hrun4⟩

/-- **Certified `sub_ext5_pow2` (`ArithSubs.emitSubExt5Pow2`, `61` instrs):**
For any `entryPc`, computes `RET0 = fieldPowTwo (mem ARG0) k` where `mem ARG1 = embed(k)`
(`k < 65536`), restores `SP = sp`, and preserves all memory outside `{SP, sp, RET0, S0}`! -/
theorem exec_subExt5Pow2 {pc retPc sp k : Nat} {x : GoldilocksExt5}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 61 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hk : k < 65536)
    (hcode : CodeAt prog pc (emitSubExt5Pow2 pc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.ARG0 = x ∧
        st.mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat k))
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st1.mem Ram.RET0 = fieldPowTwo x k ∧
        MemAgreeOn (fun a => a ≠ Ram.SP ∧ a ≠ sp ∧ a ≠ Ram.RET0 ∧ a ≠ StdRam.S0) st0.mem st1.mem) := by
  have hcodeR : CodeAt prog pc (emitPushRa ++
      ((emitLoadAbs Ram.ARG0 ++ emitStoreAbs Ram.RET0) ++
       ((emitLoadAbs Ram.ARG1 ++ emitStoreR0Abs StdRam.S0) ++
        ((emitLoadAbs StdRam.S0 ++ (emitBeqImm 0 (pc + 51) ++ ([insSubi 1] ++
          (emitStoreR0Abs StdRam.S0 ++ (emitLoadAbs Ram.RET0 ++
          (emitExt5MulAbs Ram.RET0 ++ (emitStoreAbs Ram.RET0 ++ [insJmp (pc + 28)]))))))) ++
         emitPopRaAndRet)))) := by
    simpa only [emitSubExt5Pow2, emitExt5MulAbs, List.append_assoc] using hcode
  obtain ⟨hcPush, r1⟩ := codeAt_split hcodeR (n := 14) emitPushRa_len
  obtain ⟨hcCp0, r2⟩ := codeAt_split r1 (n := 6) (by simp)
  obtain ⟨hcCp1, r3⟩ := codeAt_split (codeAt_reidx (pc + 20) r2 (by omega)) (n := 8) (by simp)
  obtain ⟨hcLoop, hcPop⟩ := codeAt_split (codeAt_reidx (pc + 28) r3 (by omega)) (n := 23) (by simp)
  obtain ⟨hcLdS, l1⟩ := codeAt_split hcLoop (n := 3) (emitLoadAbs_len _)
  obtain ⟨hcBeq, l2⟩ := codeAt_split (codeAt_reidx (pc + 31) l1 (by omega)) (n := 4) (emitBeqImm_len _ _)
  obtain ⟨hcSub, l3⟩ := codeAt_split (codeAt_reidx (pc + 35) l2 (by omega)) (n := 1) rfl
  obtain ⟨hcStS, l4⟩ := codeAt_split (codeAt_reidx (pc + 36) l3 (by omega)) (n := 5) (emitStoreR0Abs_len _)
  obtain ⟨hcLdR, l5⟩ := codeAt_split (codeAt_reidx (pc + 41) l4 (by omega)) (n := 3) (emitLoadAbs_len _)
  obtain ⟨hcMul, l6⟩ := codeAt_split (codeAt_reidx (pc + 44) l5 (by omega)) (n := 3) (emitExt5MulAbs_len _)
  obtain ⟨hcStR, hcJmp⟩ := codeAt_split (codeAt_reidx (pc + 47) l6 (by omega)) (n := 3) (emitStoreAbs_len _)
  intro fuel st0 hpc ⟨hr3, hsp, harg0, harg1⟩ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨sp', _, _, hsp', hm1⟩, hrun1⟩ :=
    exec_emitPushRa hcPush fuel st0 hpc ⟨sp, hsp, hspLo, hspHi⟩ hrun0
  have hspEq : sp' = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp'.symm.trans hsp)
    exact gl_ofNat_inj_of_lt (cok_lt_ord (by unfold Ram.CALL_STACK_BASE at *; omega))
      (cok_lt_ord (by unfold Ram.CALL_STACK_BASE at *; omega)) (by simpa [GoldilocksExt5.embed] using h)
  subst sp'
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨hm2, _⟩, hrun2⟩ :=
    exec_copyAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) hcCp0 f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨hm3, _⟩, hrun3⟩ :=
    exec_copyR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) hcCp1 f2 st2 (by omega) trivial hrun2
  have hm3Eq : st3.mem = memWrite (memWrite (memWrite (memWrite st0.mem
      Ram.SP (GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1))))
      sp (GoldilocksExt5.embed (Goldilocks.ofNat retPc)))
      Ram.RET0 x) StdRam.S0 (GoldilocksExt5.embed (Goldilocks.ofNat k)) := by
    have ha0 : st1.mem Ram.ARG0 = x := by
      rw [hm1, memWrite_ne (by unfold Ram.ARG0 Ram.CALL_STACK_BASE at *; omega),
          memWrite_ne (by decide), harg0]
    have ha1 : st2.mem Ram.ARG1 = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
      rw [hm2, memWrite_ne (by decide), hm1,
          memWrite_ne (by unfold Ram.ARG1 Ram.CALL_STACK_BASE at *; omega),
          memWrite_ne (by decide), harg1]
    rw [hm3, ha1, hm2, ha0, hm1, hr3]; rfl
  have hLoop : ∀ (n : Nat) (y : GoldilocksExt5), n < 65536 →
      ExecLeadsP prog pubIo memSize tape (pc + 28) (pc + 51)
        (fun st => st.mem Ram.RET0 = y ∧ st.mem StdRam.S0 = GoldilocksExt5.embed (Goldilocks.ofNat n))
        (fun stA stB => stB.mem Ram.RET0 = fieldPowTwo y n ∧
          MemAgreeOn (fun a => a ≠ Ram.RET0 ∧ a ≠ StdRam.S0) stA.mem stB.mem) := by
    intro n
    induction n with
    | zero =>
      intro y _ f st hp ⟨hR, hS⟩ run
      obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
        exec_emitLoadAbs (cok_lt_ord (by decide)) hcLdS f st hp trivial run
      obtain ⟨fb, stb, hfb, hsb, hrunb, hbr⟩ :=
        exec_emitBeqImm_split (by omega) hcBeq hpca hruna
      rcases hbr with ⟨_, hstb⟩ | ⟨hne, _⟩
      · exact ⟨fb, stb, by omega, by omega, by rw [hstb],
          ⟨by rw [hstb, hqa, hR]; rfl, by rw [hstb, hqa]; exact memAgreeOn_refl⟩, hrunb⟩
      · rw [hqa, hS] at hne; exact False.elim (hne rfl)
    | succ n ih =>
      intro y hn f st hp ⟨hR, hS⟩ run
      obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
        exec_emitLoadAbs (cok_lt_ord (by decide)) hcLdS f st hp trivial run
      obtain ⟨fb, stb, hfb, hsb, hrunb, hbr⟩ :=
        exec_emitBeqImm_split (by omega) hcBeq hpca hruna
      rcases hbr with ⟨heq, _⟩ | ⟨_, hstb⟩
      · rw [hqa, hS] at heq
        have h0 := gl_ofNat_inj_of_lt (cok_lt_ord hn) (cok_lt_ord (by decide)) heq
        omega
      · obtain ⟨fc, stc, hfc, hsc, hpcc, hqc, hrunc⟩ :=
          exec_subi 1 (codeAt_head hcSub) fb stb (by rw [hstb]) trivial hrunb
        obtain ⟨fd, std, hfd, hsd, hpcd, hqd, hrund⟩ :=
          exec_emitStoreR0Abs (cok_lt_ord (by decide)) hcStS fc stc hpcc trivial hrunc
        have hsub1 : (Goldilocks.ofNat (n + 1)).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat n := by
          apply gl_eq_of_toNat_eq
          rw [gl_sub_toNat_of_le (by rw [gl_toNat_ofNat_of_lt (cok_lt_ord hn), gl_toNat_ofNat_of_lt (cok_lt_ord (by decide))]; omega),
              gl_toNat_ofNat_of_lt (cok_lt_ord hn), gl_toNat_ofNat_of_lt (cok_lt_ord (by decide)),
              gl_toNat_ofNat_of_lt (cok_lt_ord (by omega))]; omega
        have hmd : std.mem = memWrite st.mem StdRam.S0 (GoldilocksExt5.embed (Goldilocks.ofNat n)) := by
          rw [hqd, hqc, hstb, hqa, hS]; simp only [GoldilocksExt5.embed, hsub1]
        obtain ⟨fe, ste, hfe, hse, hpce, hqe, hrune⟩ :=
          exec_emitLoadAbs (cok_lt_ord (by decide)) hcLdR fd std (by omega) trivial hrund
        obtain ⟨ff, stf, hff, hsf, hpcf, hqf, hrunf⟩ :=
          exec_emitExt5MulAbs (cok_lt_ord (by decide)) hcMul fe ste hpce trivial hrune
        obtain ⟨fg, stg, hfg, hsg, hpcg, hqg, hrung⟩ :=
          exec_emitStoreAbs (cok_lt_ord (by decide)) hcStR ff stf hpcf trivial hrunf
        obtain ⟨fh, sth, hfh, hsh, hpch, hqh, hrunh⟩ :=
          exec_jmp (by omega) (codeAt_head (codeAt_reidx (pc + 50) hcJmp (by omega))) fg stg hpcg trivial hrung
        have hmh : sth.mem = memWrite std.mem Ram.RET0 (y.mul y) := by
          have hRd : std.mem Ram.RET0 = y := by rw [hmd, memWrite_ne (by decide), hR]
          rw [hqh, hqg, hqf, hqe, hRd]
        obtain ⟨fi, sti, hfi, hsi, hpci, ⟨hRetI, hFrI⟩, hruni⟩ :=
          ih (y.mul y) (by omega) fh sth hpch
            ⟨by rw [hmh, memWrite_same], by rw [hmh, memWrite_ne (by decide), hmd, memWrite_same]⟩ hrunh
        refine ⟨fi, sti, by omega, by omega, hpci,
          ⟨hRetI.trans (cok_fieldPowTwo_sq y n), fun a ⟨haR, haS⟩ => by
            rw [hFrI a ⟨haR, haS⟩, hmh, memWrite_ne haR, hmd, memWrite_ne haS]⟩, hruni⟩
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨hRet4, hFr4⟩, hrun4⟩ :=
    hLoop k x hk f3 st3 (by omega)
      ⟨by rw [hm3Eq, memWrite_ne (by decide), memWrite_same], by rw [hm3Eq, memWrite_same]⟩ hrun3
  have hSP4 : st4.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
    rw [hFr4 Ram.SP (by decide), hm3Eq, memWrite_ne (by decide), memWrite_ne (by decide),
        memWrite_ne (by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega), memWrite_same]
  have hSpSlot4 : (st4.mem sp).c0 = Goldilocks.ofNat retPc := by
    rw [hFr4 sp ⟨by unfold Ram.RET0 Ram.CALL_STACK_BASE at *; omega,
        by unfold StdRam.S0 Ram.CALL_STACK_BASE at *; omega⟩,
        hm3Eq, memWrite_ne (by unfold StdRam.S0 Ram.CALL_STACK_BASE at *; omega),
        memWrite_ne (by unfold Ram.RET0 Ram.CALL_STACK_BASE at *; omega), memWrite_same]; rfl
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨sp2, hsp2Ord, hsp2, hm5⟩, hrun5⟩ :=
    exec_emitPopRaAndRet hret hcPop f4 st4 hpc4
      ⟨sp, hSP4, cok_lt_ord (by unfold Ram.CALL_STACK_BASE at *; omega), hSpSlot4,
        by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega⟩ hrun4
  have hsp2Eq : sp2 = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp2.symm.trans hSP4)
    have h1 := gl_ofNat_inj_of_lt (a := sp2 + 1) (b := sp + 1) hsp2Ord
      (cok_lt_ord (by unfold Ram.CALL_STACK_BASE at *; omega)) (by simpa [GoldilocksExt5.embed] using h)
    omega
  subst sp2
  refine ⟨f5, st5, by omega, by omega, hpc5,
    ⟨by rw [hm5, memWrite_same],
     by rw [hm5, memWrite_ne (by decide), hRet4],
     fun a ⟨haSP, haSp, haR, haS⟩ => by
      rw [hm5, memWrite_ne haSP, hFr4 a ⟨haR, haS⟩, hm3Eq,
          memWrite_ne haS, memWrite_ne haR, memWrite_ne haSp, memWrite_ne haSP]⟩, hrun5⟩

end CokMicroHelpers

/-! ## 4. Exact Production Emitters (`10231..11066`, `835` Instrs) -/

/-- Outer loop initialization (`10231..10237`, `6` instrs): `t[5] = 0`. -/
def emitP4CokInit : List VmInstr :=
  [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 5)

/-- Outer loop guard (`10237..10245`, `8` instrs): `if t[5] == t[1] then jmp 12728`. -/
def emitP4CokOuterGuard : List VmInstr :=
  emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++
  emitLoadAbs (Hop3ProdRam.t 5) ++ [insBeq 2 12728]

/-- Selectors & lookup publics & node-sweep setup (`10245..10579`, `334` instrs). -/
def emitP4CokHeader (pcs : Hop3Phase4CokSubPcs := hop3CokProdSubPcs) : List VmInstr :=
  -- `ci = shard_act_ci[pos]`, `k = hdr_log_deg[sh_base + pos]` (`35`, `10245..10280`):
  (emitLoadIdx Hop3ProdRam.shardActCi (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 6)) ++
  (emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++
   [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 7)) ++
  (emitLoadIdx Hop3ProdRam.hdrLogDeg (Hop3ProdRam.t 7) ++ emitStoreR0Abs (Hop3ProdRam.t 7)) ++
  -- `zeta_pow_n`, `van`, `inv_van` (`34`, `10280..10314`):
  (emitLoadAbs Hop3ProdRam.zeta ++ emitStoreAbs Ram.ARG0 ++
   emitLoadAbs (Hop3ProdRam.t 7) ++ emitStoreR0Abs Ram.ARG1 ++
   [insJal pcs.ext5Pow2Pc] ++
   emitLoadAbs Ram.RET0 ++ emitStoreAbs Hop3ProdRam.zetaPowN ++
   emitExt5SubAbs Ram.CONST_ONE ++ emitStoreAbs (Hop3ProdRam.t 12) ++
   [insJal pcs.ext5InvPc] ++
   emitLoadAbs Ram.RET0 ++ emitStoreAbs (Hop3ProdRam.t 8)) ++
  -- `is_first` (`16`, `10314..10330`):
  (emitLoadAbs Hop3ProdRam.zeta ++ emitExt5SubAbs Ram.CONST_ONE ++ [insJal pcs.ext5InvPc] ++
   emitLoadAbs Ram.RET0 ++ emitExt5MulAbs (Hop3ProdRam.t 12) ++ emitStoreAbs (Hop3ProdRam.t 9)) ++
  -- `last`, `is_trans`, `is_last` (`29`, `10330..10359`):
  (emitLoadIdx Hop3ProdRam.invTwoAdicRoots (Hop3ProdRam.t 7) ++ [insExt5FromR0] ++
   emitStoreAbs (Hop3ProdRam.t 13) ++
   emitLoadAbs Hop3ProdRam.zeta ++ emitExt5SubAbs (Hop3ProdRam.t 13) ++
   emitStoreAbs (Hop3ProdRam.t 11) ++ [insJal pcs.ext5InvPc] ++
   emitLoadAbs Ram.RET0 ++ emitExt5MulAbs (Hop3ProdRam.t 12) ++ emitStoreAbs (Hop3ProdRam.t 10)) ++
  -- `PUBLICS[0..10]` from `BETA_C`, `GAMMA_C` (`60`, `10359..10419`):
  ((List.range 5).flatMap fun j =>
    emitLoadAbs (Hop3ProdRam.betaC + j) ++ emitStoreAbs (Hop3ProdRam.publics + j) ++
    emitLoadAbs (Hop3ProdRam.gammaC + j) ++ emitStoreAbs (Hop3ProdRam.publics + 5 + j)) ++
  -- `acc_in` (`33`, `10419..10452`):
  (emitLoadAbs (Hop3ProdRam.t 5) ++ emitBneImmSkip 0 10437 10427 ++
   emitLoadIdx Hop3ProdRam.hdrShardAcc (Hop3ProdRam.t 0) ++ emitStoreAbs (Hop3ProdRam.t 12) ++
   [insJmp 10452] ++
   [insSubi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 13) ++
   emitLoadIdx Hop3ProdRam.shardInterm (Hop3ProdRam.t 13) ++ emitStoreAbs (Hop3ProdRam.t 12)) ++
  -- `acc_out` + `PUBLICS[10..20]` (`99`, `10452..10551`):
  (emitLoadIdx Hop3ProdRam.shardInterm (Hop3ProdRam.t 5) ++ emitStoreAbs (Hop3ProdRam.t 13) ++
   (List.range 5).flatMap fun j =>
    emitLoadAbs (Hop3ProdRam.t 12) ++ [insExt5GetLimb j] ++ emitStoreR0Abs (Hop3ProdRam.publics + 10 + j) ++
    emitLoadAbs (Hop3ProdRam.t 13) ++ [insExt5GetLimb j] ++ emitStoreR0Abs (Hop3ProdRam.publics + 15 + j)) ++
  -- Node-sweep init (`28`, `10551..10579`):
  (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 6) CmOff.NODE_OFF ++ emitStoreR0Abs (Hop3ProdRam.t 12) ++
   emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 6) CmOff.NODE_LEN ++ emitStoreR0Abs (Hop3ProdRam.t 13) ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 14))

/-- Node DAG sweep (`10579..10970`, `391` instrs, `p4_cok_nd` .. `p4_cok_nd_done`). -/
def emitP4CokNodes : List VmInstr :=
  -- Guard (`8`, `10579..10587`):
  (emitLoadAbs (Hop3ProdRam.t 13) ++ [insMovFromR0 2] ++
   emitLoadAbs (Hop3ProdRam.t 14) ++ [insBeq 2 10970]) ++
  -- Load packed node & tag (`15`, `10587..10602`):
  (emitLoadAbs (Hop3ProdRam.t 12) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 14) ++
   [insAddR 2, insAddi Hop3ProdRam.nodeMeta, insMovFromR0 1, insLoadMem 0] ++
   emitStoreAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 0]) ++
  -- Tag dispatch (`36`, `10602..10638`):
  (emitBeqImm 0 10666 ++ emitBeqImm 1 10686 ++ emitBeqImm 2 10790 ++
   emitBeqImm 3 10809 ++ emitBeqImm 4 10816 ++ emitBeqImm 5 10823 ++
   emitBeqImm 6 10830 ++ emitBeqImm 7 10870 ++ emitBeqImm 8 10910) ++
  -- Tag 9: Neg (`28`, `10638..10666`):
  (emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++
   emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 16) ++ emitStoreAbs (Hop3ProdRam.t 17) ++
   emitLoadAbs Ram.CONST_ZERO ++ emitExt5SubAbs (Hop3ProdRam.t 17) ++
   emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
  -- Tag 0: Const (`20`, `10666..10686`):
  (emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++
   emitLoadIdx Hop3ProdRam.constPool (Hop3ProdRam.t 16) ++ [insExt5FromR0] ++
   emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
  -- Tag 1: Var (`104`, `10686..10790`):
  (emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++
   emitBeqImm 0 10710 ++ emitBeqImm 1 10722 ++
   emitLoadIdx Hop3ProdRam.actS2Mat (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++ [insJmp 10733] ++
   emitLoadIdx Hop3ProdRam.actPrepMat (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++ [insJmp 10733] ++
   emitLoadIdx Hop3ProdRam.actS1Mat (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++
   -- `p4_cn1_rd = 10733` (`57`, `10733..10790`):
   emitLoadIdx Hop3ProdRam.matW (Hop3ProdRam.t 16) ++ [insMovFromR0 2] ++
   emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 2, insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
   emitLoadIdx Hop3ProdRam.matClOff (Hop3ProdRam.t 16) ++ [insMovFromR0 2] ++
   emitLoadAbs (Hop3ProdRam.t 17) ++ [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
   emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 3, insMovFromR0 2] ++
   emitLoadAbs (Hop3ProdRam.t 17) ++ [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
   emitLoadIdx Hop3ProdRam.claimedVals (Hop3ProdRam.t 17) ++ emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
  -- Tag 2: Public (`19`, `10790..10809`):
  (emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++
   emitLoadIdx Hop3ProdRam.publics (Hop3ProdRam.t 16) ++ emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
  -- Tags 3, 4, 5: Selectors (`21`, `10809..10830`):
  (emitLoadAbs (Hop3ProdRam.t 9) ++ emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
  (emitLoadAbs (Hop3ProdRam.t 10) ++ emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
  (emitLoadAbs (Hop3ProdRam.t 11) ++ emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
  -- Tag 6: Add (`40`, `10830..10870`):
  (emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
   emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitStoreAbs (Hop3ProdRam.t 18) ++
   emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
   emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitExt5AddAbs (Hop3ProdRam.t 18) ++
   emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
  -- Tag 7: Sub (`40`, `10870..10910`):
  (emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
   emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitStoreAbs (Hop3ProdRam.t 18) ++
   emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
   emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitExt5SubAbs (Hop3ProdRam.t 18) ++
   emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
  -- Tag 8: Mul (`39`, `10910..10949`):
  (emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
   emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitStoreAbs (Hop3ProdRam.t 18) ++
   emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
   emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitExt5MulAbs (Hop3ProdRam.t 18) ++
   emitStoreAbs (Hop3ProdRam.t 16)) ++
  -- `p4_cn_store = 10949` (`21`, `10949..10970`):
  (emitStoreIdxFrom Hop3ProdRam.nodeH (Hop3ProdRam.t 14) (Hop3ProdRam.t 16) ++
   emitLoadAbs (Hop3ProdRam.t 14) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 14) ++ [insJmp 10579])

/-- Zeros Horner fold (`10970..11066`, `96` instrs, `p4_cok_nd_done` .. `p4_cok_z_done`). -/
def emitP4CokZeros : List VmInstr :=
  -- Init (`33`, `10970..11003`):
  ([insMoviNat 0, insExt5FromR0] ++ emitStoreAbs (Hop3ProdRam.t 9) ++
   emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 6) CmOff.ZERO_OFF ++ emitStoreR0Abs (Hop3ProdRam.t 12) ++
   emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 6) CmOff.ZERO_LEN ++ emitStoreR0Abs (Hop3ProdRam.t 13) ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 14)) ++
  -- `p4_cok_z = 11003` (`63`, `11003..11066`):
  (emitLoadAbs (Hop3ProdRam.t 13) ++ [insMovFromR0 2] ++
   emitLoadAbs (Hop3ProdRam.t 14) ++ [insBeq 2 11066] ++
   emitLoadAbs (Hop3ProdRam.t 12) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 14) ++
   [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 15) ++
   emitLoadIdx Hop3ProdRam.zeros (Hop3ProdRam.t 15) ++ emitStoreR0Abs (Hop3ProdRam.t 15) ++
   emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 15) ++ emitStoreAbs (Hop3ProdRam.t 16) ++
   emitLoadAbs (Hop3ProdRam.t 9) ++ emitExt5MulAbs Hop3ProdRam.alpha ++
   emitExt5AddAbs (Hop3ProdRam.t 16) ++ emitStoreAbs (Hop3ProdRam.t 9) ++
   emitLoadAbs (Hop3ProdRam.t 14) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 14) ++ [insJmp 11003])

@[simp] theorem emitP4CokInit_length : emitP4CokInit.length = 6 := by simp [emitP4CokInit]
@[simp] theorem emitP4CokOuterGuard_length : emitP4CokOuterGuard.length = 8 := by simp [emitP4CokOuterGuard]

@[simp] theorem emitP4CokHeader_length (pcs : Hop3Phase4CokSubPcs) :
    (emitP4CokHeader pcs).length = 334 := by
  simp only [emitP4CokHeader, List.range_succ, List.range_zero, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons,
    List.length_nil, emitLoadAbs_len, emitStoreAbs_len, emitStoreR0Abs_len, emitExt5MulAbs_len,
    emitExt5SubAbs_len, emitLoadIdx_len, emitLoadCm_len, emitBneImmSkip_len]

@[simp] theorem emitP4CokNodes_length : emitP4CokNodes.length = 391 := by
  simp only [emitP4CokNodes, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitStoreAbs_len, emitStoreR0Abs_len, emitExt5AddAbs_len,
    emitExt5SubAbs_len, emitExt5MulAbs_len, emitLoadIdx_len, emitStoreIdxFrom_len, emitBeqImm_len]

@[simp] theorem emitP4CokZeros_length : emitP4CokZeros.length = 96 := by
  simp only [emitP4CokZeros, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitStoreAbs_len, emitStoreR0Abs_len, emitExt5AddAbs_len,
    emitExt5MulAbs_len, emitLoadIdx_len, emitLoadCm_len]

/-! ## 5. Certified Proofs: Header (`10245..10579`), Nodes (`10579..10970`), Zeros (`10970..11066`) -/

section CokNodesProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem exec_copyBetaGamma5 {pc : Nat} {beta gamma : GoldilocksExt5}
    (hcode : CodeAt prog pc ((List.range 5).flatMap fun j =>
      emitLoadAbs (Hop3ProdRam.betaC + j) ++ emitStoreAbs (Hop3ProdRam.publics + j) ++
      emitLoadAbs (Hop3ProdRam.gammaC + j) ++ emitStoreAbs (Hop3ProdRam.publics + 5 + j))) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 60)
      (fun st =>
        (∀ j : Fin 5, st.mem (Hop3ProdRam.betaC + j.val) = GoldilocksExt5.embed (ext5GetLimb beta j.val)) ∧
        (∀ j : Fin 5, st.mem (Hop3ProdRam.gammaC + j.val) = GoldilocksExt5.embed (ext5GetLimb gamma j.val)))
      (fun st0 st1 =>
        (∀ j : Fin 5, st1.mem (Hop3ProdRam.publics + j.val) = GoldilocksExt5.embed (ext5GetLimb beta j.val)) ∧
        (∀ j : Fin 5, st1.mem (Hop3ProdRam.publics + 5 + j.val) = GoldilocksExt5.embed (ext5GetLimb gamma j.val)) ∧
        MemAgreeOn (fun a => ¬ (Hop3ProdRam.publics ≤ a ∧ a < Hop3ProdRam.publics + 10)) st0.mem st1.mem) := by
  have h1 : ∀ (j : Nat), j < 5 → ∀ (p : Nat),
      CodeAt prog p ((emitLoadAbs (Hop3ProdRam.betaC + j) ++ emitStoreAbs (Hop3ProdRam.publics + j)) ++
        (emitLoadAbs (Hop3ProdRam.gammaC + j) ++ emitStoreAbs (Hop3ProdRam.publics + 5 + j))) →
      ExecLeadsP prog pubIo memSize tape p (p + 12) (fun _ => True)
        (fun s0 s1 =>
          s1.mem = memWrite (memWrite s0.mem (Hop3ProdRam.publics + j) (s0.mem (Hop3ProdRam.betaC + j)))
            (Hop3ProdRam.publics + 5 + j) (s0.mem (Hop3ProdRam.gammaC + j))) := by
    intro j hj p hc
    obtain ⟨hcA, hcB⟩ := codeAt_split hc (n := 6) (by simp)
    intro f s0 hp _ run
    obtain ⟨f1, s1, hf1, hs1, hp1, ⟨hm1, _⟩, r1⟩ :=
      exec_copyAbs (cok_lt_ord (by unfold Hop3ProdRam.betaC; omega))
        (cok_lt_ord (by unfold Hop3ProdRam.publics; omega)) hcA f s0 hp trivial run
    obtain ⟨f2, s2, hf2, hs2, hp2, ⟨hm2, _⟩, r2⟩ :=
      exec_copyAbs (cok_lt_ord (by unfold Hop3ProdRam.gammaC; omega))
        (cok_lt_ord (by unfold Hop3ProdRam.publics; omega)) hcB f1 s1 hp1 trivial r1
    have hgb : Hop3ProdRam.gammaC + j ≠ Hop3ProdRam.publics + j := by
      unfold Hop3ProdRam.gammaC Hop3ProdRam.publics; omega
    exact ⟨f2, s2, by omega, by omega, by omega, by dsimp only; rw [hm2, hm1, memWrite_ne hgb], r2⟩
  have hExp : ((List.range 5).flatMap fun j =>
      emitLoadAbs (Hop3ProdRam.betaC + j) ++ emitStoreAbs (Hop3ProdRam.publics + j) ++
      emitLoadAbs (Hop3ProdRam.gammaC + j) ++ emitStoreAbs (Hop3ProdRam.publics + 5 + j)) =
      ((emitLoadAbs (Hop3ProdRam.betaC + 0) ++ emitStoreAbs (Hop3ProdRam.publics + 0)) ++
       (emitLoadAbs (Hop3ProdRam.gammaC + 0) ++ emitStoreAbs (Hop3ProdRam.publics + 5 + 0))) ++
      (((emitLoadAbs (Hop3ProdRam.betaC + 1) ++ emitStoreAbs (Hop3ProdRam.publics + 1)) ++
        (emitLoadAbs (Hop3ProdRam.gammaC + 1) ++ emitStoreAbs (Hop3ProdRam.publics + 5 + 1))) ++
       (((emitLoadAbs (Hop3ProdRam.betaC + 2) ++ emitStoreAbs (Hop3ProdRam.publics + 2)) ++
         (emitLoadAbs (Hop3ProdRam.gammaC + 2) ++ emitStoreAbs (Hop3ProdRam.publics + 5 + 2))) ++
        (((emitLoadAbs (Hop3ProdRam.betaC + 3) ++ emitStoreAbs (Hop3ProdRam.publics + 3)) ++
          (emitLoadAbs (Hop3ProdRam.gammaC + 3) ++ emitStoreAbs (Hop3ProdRam.publics + 5 + 3))) ++
         ((emitLoadAbs (Hop3ProdRam.betaC + 4) ++ emitStoreAbs (Hop3ProdRam.publics + 4)) ++
          (emitLoadAbs (Hop3ProdRam.gammaC + 4) ++ emitStoreAbs (Hop3ProdRam.publics + 5 + 4)))))) := by
    simp [List.range_succ, List.append_assoc]
  rw [hExp] at hcode
  obtain ⟨c0, r1⟩ := codeAt_split hcode (n := 12) (by simp)
  obtain ⟨c1, r2⟩ := codeAt_split r1 (n := 12) (by simp)
  obtain ⟨c2, r3⟩ := codeAt_split (codeAt_reidx (pc + 24) r2 (by omega)) (n := 12) (by simp)
  obtain ⟨c3, c4⟩ := codeAt_split (codeAt_reidx (pc + 36) r3 (by omega)) (n := 12) (by simp)
  intro fuel st0 hpc ⟨hB, hG⟩ hrun0
  obtain ⟨f1, st1, hf1, hs1, hp1, hm1, r1'⟩ := h1 0 (by decide) pc c0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hp2, hm2, r2'⟩ := h1 1 (by decide) (pc + 12) c1 f1 st1 hp1 trivial r1'
  obtain ⟨f3, st3, hf3, hs3, hp3, hm3, r3'⟩ := h1 2 (by decide) (pc + 24) c2 f2 st2 (by omega) trivial r2'
  obtain ⟨f4, st4, hf4, hs4, hp4, hm4, r4'⟩ := h1 3 (by decide) (pc + 36) c3 f3 st3 (by omega) trivial r3'
  obtain ⟨f5, st5, hf5, hs5, hp5, hm5, r5'⟩ :=
    h1 4 (by decide) (pc + 48) (codeAt_reidx (pc + 48) c4 (by omega)) f4 st4 (by omega) trivial r4'
  have hFr : ∀ a, ¬ (Hop3ProdRam.publics ≤ a ∧ a < Hop3ProdRam.publics + 10) → st5.mem a = st0.mem a := by
    intro a ha
    rw [hm5, memWrite_ne (by omega), memWrite_ne (by omega),
        hm4, memWrite_ne (by omega), memWrite_ne (by omega),
        hm3, memWrite_ne (by omega), memWrite_ne (by omega),
        hm2, memWrite_ne (by omega), memWrite_ne (by omega),
        hm1, memWrite_ne (by omega), memWrite_ne (by omega)]
  have hBC : ∀ j < 5, st1.mem (Hop3ProdRam.betaC + j) = st0.mem (Hop3ProdRam.betaC + j) ∧
      st2.mem (Hop3ProdRam.betaC + j) = st0.mem (Hop3ProdRam.betaC + j) ∧
      st3.mem (Hop3ProdRam.betaC + j) = st0.mem (Hop3ProdRam.betaC + j) ∧
      st4.mem (Hop3ProdRam.betaC + j) = st0.mem (Hop3ProdRam.betaC + j) := fun j hj => by
    unfold Hop3ProdRam.betaC Hop3ProdRam.publics at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm1, memWrite_ne (by omega), memWrite_ne (by omega)]
    · rw [hm2, memWrite_ne (by omega), memWrite_ne (by omega), hm1, memWrite_ne (by omega), memWrite_ne (by omega)]
    · rw [hm3, memWrite_ne (by omega), memWrite_ne (by omega), hm2, memWrite_ne (by omega), memWrite_ne (by omega),
          hm1, memWrite_ne (by omega), memWrite_ne (by omega)]
    · rw [hm4, memWrite_ne (by omega), memWrite_ne (by omega), hm3, memWrite_ne (by omega), memWrite_ne (by omega),
          hm2, memWrite_ne (by omega), memWrite_ne (by omega), hm1, memWrite_ne (by omega), memWrite_ne (by omega)]
  have hGC : ∀ j < 5, st1.mem (Hop3ProdRam.gammaC + j) = st0.mem (Hop3ProdRam.gammaC + j) ∧
      st2.mem (Hop3ProdRam.gammaC + j) = st0.mem (Hop3ProdRam.gammaC + j) ∧
      st3.mem (Hop3ProdRam.gammaC + j) = st0.mem (Hop3ProdRam.gammaC + j) ∧
      st4.mem (Hop3ProdRam.gammaC + j) = st0.mem (Hop3ProdRam.gammaC + j) := fun j hj => by
    unfold Hop3ProdRam.gammaC Hop3ProdRam.publics at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm1, memWrite_ne (by omega), memWrite_ne (by omega)]
    · rw [hm2, memWrite_ne (by omega), memWrite_ne (by omega), hm1, memWrite_ne (by omega), memWrite_ne (by omega)]
    · rw [hm3, memWrite_ne (by omega), memWrite_ne (by omega), hm2, memWrite_ne (by omega), memWrite_ne (by omega),
          hm1, memWrite_ne (by omega), memWrite_ne (by omega)]
    · rw [hm4, memWrite_ne (by omega), memWrite_ne (by omega), hm3, memWrite_ne (by omega), memWrite_ne (by omega),
          hm2, memWrite_ne (by omega), memWrite_ne (by omega), hm1, memWrite_ne (by omega), memWrite_ne (by omega)]
  refine ⟨f5, st5, by omega, by omega, by omega, ⟨?_, ?_, hFr⟩, r5'⟩
  · intro j
    fin_cases j
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_ne (by decide), memWrite_ne (by decide),
          hm2, memWrite_ne (by decide), memWrite_ne (by decide),
          hm1, memWrite_ne (by decide), memWrite_same]; exact hB 0
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_ne (by decide), memWrite_ne (by decide),
          hm2, memWrite_ne (by decide), memWrite_same, (hBC 1 (by decide)).1]; exact hB 1
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_ne (by decide), memWrite_same, (hBC 2 (by decide)).2.1]; exact hB 2
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_same, (hBC 3 (by decide)).2.2.1]; exact hB 3
    · rw [hm5, memWrite_ne (by decide), memWrite_same, (hBC 4 (by decide)).2.2.2]; exact hB 4
  · intro j
    fin_cases j
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_ne (by decide), memWrite_ne (by decide),
          hm2, memWrite_ne (by decide), memWrite_ne (by decide),
          hm1, memWrite_same]; exact hG 0
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_ne (by decide), memWrite_ne (by decide),
          hm2, memWrite_same, (hGC 1 (by decide)).1]; exact hG 1
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_same, (hGC 2 (by decide)).2.1]; exact hG 2
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_same, (hGC 3 (by decide)).2.2.1]; exact hG 3
    · rw [hm5, memWrite_same, (hGC 4 (by decide)).2.2.2]; exact hG 4

private theorem exec_unpackAcc5 {pc : Nat} {accIn accOut : GoldilocksExt5}
    (hcode : CodeAt prog pc ((List.range 5).flatMap fun j =>
      emitLoadAbs (Hop3ProdRam.t 12) ++ [insExt5GetLimb j] ++ emitStoreR0Abs (Hop3ProdRam.publics + 10 + j) ++
      emitLoadAbs (Hop3ProdRam.t 13) ++ [insExt5GetLimb j] ++ emitStoreR0Abs (Hop3ProdRam.publics + 15 + j))) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 90)
      (fun st => st.mem (Hop3ProdRam.t 12) = accIn ∧ st.mem (Hop3ProdRam.t 13) = accOut)
      (fun st0 st1 =>
        (∀ j : Fin 5, st1.mem (Hop3ProdRam.publics + 10 + j.val) = GoldilocksExt5.embed (ext5GetLimb accIn j.val)) ∧
        (∀ j : Fin 5, st1.mem (Hop3ProdRam.publics + 15 + j.val) = GoldilocksExt5.embed (ext5GetLimb accOut j.val)) ∧
        MemAgreeOn (fun a => ¬ (Hop3ProdRam.publics + 10 ≤ a ∧ a < Hop3ProdRam.publics + 20)) st0.mem st1.mem) := by
  have h1 : ∀ (j : Nat), j < 5 → ∀ (p : Nat),
      CodeAt prog p ((emitLoadAbs (Hop3ProdRam.t 12) ++ [insExt5GetLimb j] ++ emitStoreR0Abs (Hop3ProdRam.publics + 10 + j)) ++
        (emitLoadAbs (Hop3ProdRam.t 13) ++ [insExt5GetLimb j] ++ emitStoreR0Abs (Hop3ProdRam.publics + 15 + j))) →
      ExecLeadsP prog pubIo memSize tape p (p + 18) (fun _ => True)
        (fun s0 s1 =>
          s1.mem = memWrite (memWrite s0.mem (Hop3ProdRam.publics + 10 + j)
              (GoldilocksExt5.embed (ext5GetLimb (s0.mem (Hop3ProdRam.t 12)) j)))
            (Hop3ProdRam.publics + 15 + j)
            (GoldilocksExt5.embed (ext5GetLimb (s0.mem (Hop3ProdRam.t 13)) j))) := by
    intro j hj p hc
    obtain ⟨hcA, hcB⟩ := codeAt_split hc (n := 9) (by simp)
    intro f s0 hp _ run
    obtain ⟨f1, s1, hf1, hs1, hp1, hm1, r1⟩ :=
      exec_unpackLimbTo (cok_lt_ord (by decide)) hj
        (cok_lt_ord (by unfold Hop3ProdRam.publics; omega)) hcA f s0 hp trivial run
    obtain ⟨f2, s2, hf2, hs2, hp2, hm2, r2⟩ :=
      exec_unpackLimbTo (cok_lt_ord (by decide)) hj
        (cok_lt_ord (by unfold Hop3ProdRam.publics; omega)) hcB f1 s1 hp1 trivial r1
    have hne : Hop3ProdRam.t 13 ≠ Hop3ProdRam.publics + 10 + j := by
      unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.publics; omega
    exact ⟨f2, s2, by omega, by omega, by omega, by dsimp only; rw [hm2, hm1, memWrite_ne hne], r2⟩
  have hExp : ((List.range 5).flatMap fun j =>
      emitLoadAbs (Hop3ProdRam.t 12) ++ [insExt5GetLimb j] ++ emitStoreR0Abs (Hop3ProdRam.publics + 10 + j) ++
      emitLoadAbs (Hop3ProdRam.t 13) ++ [insExt5GetLimb j] ++ emitStoreR0Abs (Hop3ProdRam.publics + 15 + j)) =
      ((emitLoadAbs (Hop3ProdRam.t 12) ++ [insExt5GetLimb 0] ++ emitStoreR0Abs (Hop3ProdRam.publics + 10 + 0)) ++
       (emitLoadAbs (Hop3ProdRam.t 13) ++ [insExt5GetLimb 0] ++ emitStoreR0Abs (Hop3ProdRam.publics + 15 + 0))) ++
      (((emitLoadAbs (Hop3ProdRam.t 12) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.publics + 10 + 1)) ++
        (emitLoadAbs (Hop3ProdRam.t 13) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.publics + 15 + 1))) ++
       (((emitLoadAbs (Hop3ProdRam.t 12) ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (Hop3ProdRam.publics + 10 + 2)) ++
         (emitLoadAbs (Hop3ProdRam.t 13) ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (Hop3ProdRam.publics + 15 + 2))) ++
        (((emitLoadAbs (Hop3ProdRam.t 12) ++ [insExt5GetLimb 3] ++ emitStoreR0Abs (Hop3ProdRam.publics + 10 + 3)) ++
          (emitLoadAbs (Hop3ProdRam.t 13) ++ [insExt5GetLimb 3] ++ emitStoreR0Abs (Hop3ProdRam.publics + 15 + 3))) ++
         ((emitLoadAbs (Hop3ProdRam.t 12) ++ [insExt5GetLimb 4] ++ emitStoreR0Abs (Hop3ProdRam.publics + 10 + 4)) ++
          (emitLoadAbs (Hop3ProdRam.t 13) ++ [insExt5GetLimb 4] ++ emitStoreR0Abs (Hop3ProdRam.publics + 15 + 4)))))) := by
    simp [List.range_succ, List.append_assoc]
  rw [hExp] at hcode
  obtain ⟨c0, r1⟩ := codeAt_split hcode (n := 18) (by simp)
  obtain ⟨c1, r2⟩ := codeAt_split r1 (n := 18) (by simp)
  obtain ⟨c2, r3⟩ := codeAt_split (codeAt_reidx (pc + 36) r2 (by omega)) (n := 18) (by simp)
  obtain ⟨c3, c4⟩ := codeAt_split (codeAt_reidx (pc + 54) r3 (by omega)) (n := 18) (by simp)
  intro fuel st0 hpc ⟨hIn, hOut⟩ hrun0
  obtain ⟨f1, st1, hf1, hs1, hp1, hm1, r1'⟩ := h1 0 (by decide) pc c0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hp2, hm2, r2'⟩ := h1 1 (by decide) (pc + 18) c1 f1 st1 hp1 trivial r1'
  obtain ⟨f3, st3, hf3, hs3, hp3, hm3, r3'⟩ := h1 2 (by decide) (pc + 36) c2 f2 st2 (by omega) trivial r2'
  obtain ⟨f4, st4, hf4, hs4, hp4, hm4, r4'⟩ := h1 3 (by decide) (pc + 54) c3 f3 st3 (by omega) trivial r3'
  obtain ⟨f5, st5, hf5, hs5, hp5, hm5, r5'⟩ :=
    h1 4 (by decide) (pc + 72) (codeAt_reidx (pc + 72) c4 (by omega)) f4 st4 (by omega) trivial r4'
  have hFr : ∀ a, ¬ (Hop3ProdRam.publics + 10 ≤ a ∧ a < Hop3ProdRam.publics + 20) → st5.mem a = st0.mem a := by
    intro a ha
    rw [hm5, memWrite_ne (by omega), memWrite_ne (by omega),
        hm4, memWrite_ne (by omega), memWrite_ne (by omega),
        hm3, memWrite_ne (by omega), memWrite_ne (by omega),
        hm2, memWrite_ne (by omega), memWrite_ne (by omega),
        hm1, memWrite_ne (by omega), memWrite_ne (by omega)]
  have hT12 : st1.mem (Hop3ProdRam.t 12) = accIn ∧ st2.mem (Hop3ProdRam.t 12) = accIn ∧
      st3.mem (Hop3ProdRam.t 12) = accIn ∧ st4.mem (Hop3ProdRam.t 12) = accIn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm1, memWrite_ne (by decide), memWrite_ne (by decide), hIn]
    · rw [hm2, memWrite_ne (by decide), memWrite_ne (by decide), hm1, memWrite_ne (by decide), memWrite_ne (by decide), hIn]
    · rw [hm3, memWrite_ne (by decide), memWrite_ne (by decide), hm2, memWrite_ne (by decide), memWrite_ne (by decide),
          hm1, memWrite_ne (by decide), memWrite_ne (by decide), hIn]
    · rw [hm4, memWrite_ne (by decide), memWrite_ne (by decide), hm3, memWrite_ne (by decide), memWrite_ne (by decide),
          hm2, memWrite_ne (by decide), memWrite_ne (by decide), hm1, memWrite_ne (by decide), memWrite_ne (by decide), hIn]
  have hT13 : st1.mem (Hop3ProdRam.t 13) = accOut ∧ st2.mem (Hop3ProdRam.t 13) = accOut ∧
      st3.mem (Hop3ProdRam.t 13) = accOut ∧ st4.mem (Hop3ProdRam.t 13) = accOut := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm1, memWrite_ne (by decide), memWrite_ne (by decide), hOut]
    · rw [hm2, memWrite_ne (by decide), memWrite_ne (by decide), hm1, memWrite_ne (by decide), memWrite_ne (by decide), hOut]
    · rw [hm3, memWrite_ne (by decide), memWrite_ne (by decide), hm2, memWrite_ne (by decide), memWrite_ne (by decide),
          hm1, memWrite_ne (by decide), memWrite_ne (by decide), hOut]
    · rw [hm4, memWrite_ne (by decide), memWrite_ne (by decide), hm3, memWrite_ne (by decide), memWrite_ne (by decide),
          hm2, memWrite_ne (by decide), memWrite_ne (by decide), hm1, memWrite_ne (by decide), memWrite_ne (by decide), hOut]
  refine ⟨f5, st5, by omega, by omega, by omega, ⟨?_, ?_, hFr⟩, r5'⟩
  · intro j
    fin_cases j
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_ne (by decide), memWrite_ne (by decide),
          hm2, memWrite_ne (by decide), memWrite_ne (by decide),
          hm1, memWrite_ne (by decide), memWrite_same, hIn]
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_ne (by decide), memWrite_ne (by decide),
          hm2, memWrite_ne (by decide), memWrite_same, hT12.1]
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_ne (by decide), memWrite_same, hT12.2.1]
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_same, hT12.2.2.1]
    · rw [hm5, memWrite_ne (by decide), memWrite_same, hT12.2.2.2]
  · intro j
    fin_cases j
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_ne (by decide), memWrite_ne (by decide),
          hm2, memWrite_ne (by decide), memWrite_ne (by decide),
          hm1, memWrite_same, hOut]
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_ne (by decide), memWrite_ne (by decide),
          hm2, memWrite_same, hT13.1]
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_ne (by decide), memWrite_ne (by decide),
          hm3, memWrite_same, hT13.2.1]
    · rw [hm5, memWrite_ne (by decide), memWrite_ne (by decide),
          hm4, memWrite_same, hT13.2.2.1]
    · rw [hm5, memWrite_same, hT13.2.2.2]

/-- **Certified Selectors, Lookup Publics & Node-Sweep Init (`10245 → 10579`, `334` instrs):**
Computes `zetaPowN = fieldPowTwo zeta k`, `selectorsAt (F := Goldilocks) k zeta` into `t[8..11]`,
populates `publics[0..20] = lookupPublics (F := Goldilocks) beta gamma accIn accOut`, and loads
`t[12] = nodeOff`, `t[13] = nodeLen`, `t[14] = 0`, preserving `SP = sp` and all memory outside
`{SP, sp, ARG0, ARG1, RET0, S0, zetaPowN, publics[0..20), t[6..15)}`. -/
theorem exec_p4CokHeader {pcs : Hop3Phase4CokSubPcs}
    {s pos ci k sp nodeOff nodeLen : Nat}
    {beta gamma zeta shardAcc prevInterm curInterm : GoldilocksExt5}
    (hs : s < 8) (hpos : pos < 32) (hci : ci < Hop3ProdRam.maxCirc) (hk : k ≤ 32)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hsubs : Hop3Phase4CokSubsCode prog pcs)
    (hcode : CodeAt prog 10245 (emitP4CokHeader pcs)) :
    ExecLeadsP prog pubIo memSize tape 10245 10579
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Ram.CONST_ONE = GoldilocksExt5.one ∧
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat s) ∧
        st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (32 * s)) ∧
        st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat pos) ∧
        st.mem Hop3ProdRam.zeta = zeta ∧
        st.mem (Hop3ProdRam.invTwoAdicRoots + k) = GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k).inv ∧
        st.mem (Hop3ProdRam.shardActCi + pos) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        st.mem (Hop3ProdRam.hdrLogDeg + 32 * s + pos) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
        st.mem (Hop3ProdRam.hdrShardAcc + s) = shardAcc ∧
        (pos > 0 → st.mem (Hop3ProdRam.shardInterm + (pos - 1)) = prevInterm) ∧
        st.mem (Hop3ProdRam.shardInterm + pos) = curInterm ∧
        st.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_OFF) = GoldilocksExt5.embed (Goldilocks.ofNat nodeOff) ∧
        st.mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_LEN) = GoldilocksExt5.embed (Goldilocks.ofNat nodeLen) ∧
        (∀ j : Fin 5, st.mem (Hop3ProdRam.betaC + j.val) = GoldilocksExt5.embed (ext5GetLimb beta j.val)) ∧
        (∀ j : Fin 5, st.mem (Hop3ProdRam.gammaC + j.val) = GoldilocksExt5.embed (ext5GetLimb gamma j.val)))
      (fun st0 st1 =>
        let sels := selectorsAt (F := Goldilocks) k zeta
        let accIn := if pos = 0 then shardAcc else prevInterm
        let pubs := lookupPublics (F := Goldilocks) beta gamma accIn curInterm
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st1.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        st1.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
        st1.mem Hop3ProdRam.zetaPowN = fieldPowTwo zeta k ∧
        st1.mem (Hop3ProdRam.t 8) = sels.invVanishing ∧
        st1.mem (Hop3ProdRam.t 9) = sels.isFirstRow ∧
        st1.mem (Hop3ProdRam.t 10) = sels.isLastRow ∧
        st1.mem (Hop3ProdRam.t 11) = sels.isTransition ∧
        st1.mem (Hop3ProdRam.t 12) = GoldilocksExt5.embed (Goldilocks.ofNat nodeOff) ∧
        st1.mem (Hop3ProdRam.t 13) = GoldilocksExt5.embed (Goldilocks.ofNat nodeLen) ∧
        st1.mem (Hop3ProdRam.t 14) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        (∀ j < 20, st1.mem (Hop3ProdRam.publics + j) = pubs.getD j 0) ∧
        MemAgreeOn (fun a =>
          a ≠ Ram.SP ∧ a ≠ sp ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧ a ≠ StdRam.S0 ∧
          a ≠ Hop3ProdRam.zetaPowN ∧
          ¬ (Hop3ProdRam.publics ≤ a ∧ a < Hop3ProdRam.publics + 20) ∧
          ¬ (Hop3ProdRam.t 6 ≤ a ∧ a < Hop3ProdRam.t 15)) st0.mem st1.mem) := by
  -- Peel `emitP4CokHeader` into right-nested segments in `O(1)` time:
  have hcodeR : CodeAt prog 10245 (
      (emitLoadIdx Hop3ProdRam.shardActCi (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 6)) ++
      ((emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 5) ++
        [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 7)) ++
       ((emitLoadIdx Hop3ProdRam.hdrLogDeg (Hop3ProdRam.t 7) ++ emitStoreR0Abs (Hop3ProdRam.t 7)) ++
        ((emitLoadAbs Hop3ProdRam.zeta ++ emitStoreAbs Ram.ARG0) ++
         ((emitLoadAbs (Hop3ProdRam.t 7) ++ emitStoreR0Abs Ram.ARG1) ++
          ([insJal pcs.ext5Pow2Pc] ++
           ((emitLoadAbs Ram.RET0 ++ emitStoreAbs Hop3ProdRam.zetaPowN) ++
            (emitExt5SubAbs Ram.CONST_ONE ++
             (emitStoreAbs (Hop3ProdRam.t 12) ++
              ([insJal pcs.ext5InvPc] ++
               ((emitLoadAbs Ram.RET0 ++ emitStoreAbs (Hop3ProdRam.t 8)) ++
                (emitLoadAbs Hop3ProdRam.zeta ++
                 (emitExt5SubAbs Ram.CONST_ONE ++
                  ([insJal pcs.ext5InvPc] ++
                   (emitLoadAbs Ram.RET0 ++
                    (emitExt5MulAbs (Hop3ProdRam.t 12) ++
                     (emitStoreAbs (Hop3ProdRam.t 9) ++
                      (emitLoadIdx Hop3ProdRam.invTwoAdicRoots (Hop3ProdRam.t 7) ++
                       ([insExt5FromR0] ++
                        (emitStoreAbs (Hop3ProdRam.t 13) ++
                         (emitLoadAbs Hop3ProdRam.zeta ++
                          (emitExt5SubAbs (Hop3ProdRam.t 13) ++
                           (emitStoreAbs (Hop3ProdRam.t 11) ++
                            ([insJal pcs.ext5InvPc] ++
                             (emitLoadAbs Ram.RET0 ++
                              (emitExt5MulAbs (Hop3ProdRam.t 12) ++
                               (emitStoreAbs (Hop3ProdRam.t 10) ++
                                (((List.range 5).flatMap fun j =>
                                    emitLoadAbs (Hop3ProdRam.betaC + j) ++ emitStoreAbs (Hop3ProdRam.publics + j) ++
                                    emitLoadAbs (Hop3ProdRam.gammaC + j) ++ emitStoreAbs (Hop3ProdRam.publics + 5 + j)) ++
                                 (emitLoadAbs (Hop3ProdRam.t 5) ++
                                  (emitBneImmSkip 0 10437 10427 ++
                                   ((emitLoadIdx Hop3ProdRam.hdrShardAcc (Hop3ProdRam.t 0) ++ emitStoreAbs (Hop3ProdRam.t 12)) ++
                                    ([insJmp 10452] ++
                                     ([insSubi 1] ++
                                      (emitStoreR0Abs (Hop3ProdRam.t 13) ++
                                       ((emitLoadIdx Hop3ProdRam.shardInterm (Hop3ProdRam.t 13) ++ emitStoreAbs (Hop3ProdRam.t 12)) ++
                                        ((emitLoadIdx Hop3ProdRam.shardInterm (Hop3ProdRam.t 5) ++ emitStoreAbs (Hop3ProdRam.t 13)) ++
                                         (((List.range 5).flatMap fun j =>
                                             emitLoadAbs (Hop3ProdRam.t 12) ++ [insExt5GetLimb j] ++ emitStoreR0Abs (Hop3ProdRam.publics + 10 + j) ++
                                             emitLoadAbs (Hop3ProdRam.t 13) ++ [insExt5GetLimb j] ++ emitStoreR0Abs (Hop3ProdRam.publics + 15 + j)) ++
                                          ((emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 6) CmOff.NODE_OFF ++ emitStoreR0Abs (Hop3ProdRam.t 12)) ++
                                           ((emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 6) CmOff.NODE_LEN ++ emitStoreR0Abs (Hop3ProdRam.t 13)) ++
                                            ([insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 14))))))))))))))))))))))))))))))))))))))))) := by
    convert hcode using 1; simp only [emitP4CokHeader, List.append_assoc]
  obtain ⟨cCi, r1⟩ := codeAt_split hcodeR (n := 11) (by simp)
  obtain ⟨cIdx, r2⟩ := codeAt_split r1 (n := 13) (by simp)
  obtain ⟨cK, r3⟩ := codeAt_split (codeAt_reidx 10269 r2 (by omega)) (n := 11) (by simp)
  obtain ⟨cA0, r4⟩ := codeAt_split (codeAt_reidx 10280 r3 (by omega)) (n := 6) (by simp)
  obtain ⟨cA1, r5⟩ := codeAt_split (codeAt_reidx 10286 r4 (by omega)) (n := 8) (by simp)
  obtain ⟨cJalPow, r6⟩ := codeAt_split (codeAt_reidx 10294 r5 (by omega)) (n := 1) rfl
  obtain ⟨cZpn, r7⟩ := codeAt_split (codeAt_reidx 10295 r6 (by omega)) (n := 6) (by simp)
  obtain ⟨cSub1, r8⟩ := codeAt_split (codeAt_reidx 10301 r7 (by omega)) (n := 3) (emitExt5SubAbs_len _)
  obtain ⟨cStVan, r9⟩ := codeAt_split (codeAt_reidx 10304 r8 (by omega)) (n := 3) (emitStoreAbs_len _)
  obtain ⟨cJalI1, r10⟩ := codeAt_split (codeAt_reidx 10307 r9 (by omega)) (n := 1) rfl
  obtain ⟨cStIv, r11⟩ := codeAt_split (codeAt_reidx 10308 r10 (by omega)) (n := 6) (by simp)
  obtain ⟨cLdZ1, r12⟩ := codeAt_split (codeAt_reidx 10314 r11 (by omega)) (n := 3) (emitLoadAbs_len _)
  obtain ⟨cSubZ1, r13⟩ := codeAt_split (codeAt_reidx 10317 r12 (by omega)) (n := 3) (emitExt5SubAbs_len _)
  obtain ⟨cJalI2, r14⟩ := codeAt_split (codeAt_reidx 10320 r13 (by omega)) (n := 1) rfl
  obtain ⟨cLdR2, r15⟩ := codeAt_split (codeAt_reidx 10321 r14 (by omega)) (n := 3) (emitLoadAbs_len _)
  obtain ⟨cMulF, r16⟩ := codeAt_split (codeAt_reidx 10324 r15 (by omega)) (n := 3) (emitExt5MulAbs_len _)
  obtain ⟨cStF, r17⟩ := codeAt_split (codeAt_reidx 10327 r16 (by omega)) (n := 3) (emitStoreAbs_len _)
  obtain ⟨cLdGk, r18⟩ := codeAt_split (codeAt_reidx 10330 r17 (by omega)) (n := 6) (emitLoadIdx_len _ _)
  obtain ⟨cFrGk, r19⟩ := codeAt_split (codeAt_reidx 10336 r18 (by omega)) (n := 1) rfl
  obtain ⟨cStLast, r20⟩ := codeAt_split (codeAt_reidx 10337 r19 (by omega)) (n := 3) (emitStoreAbs_len _)
  obtain ⟨cLdZ2, r21⟩ := codeAt_split (codeAt_reidx 10340 r20 (by omega)) (n := 3) (emitLoadAbs_len _)
  obtain ⟨cSubZ2, r22⟩ := codeAt_split (codeAt_reidx 10343 r21 (by omega)) (n := 3) (emitExt5SubAbs_len _)
  obtain ⟨cStTr, r23⟩ := codeAt_split (codeAt_reidx 10346 r22 (by omega)) (n := 3) (emitStoreAbs_len _)
  obtain ⟨cJalI3, r24⟩ := codeAt_split (codeAt_reidx 10349 r23 (by omega)) (n := 1) rfl
  obtain ⟨cLdR3, r25⟩ := codeAt_split (codeAt_reidx 10350 r24 (by omega)) (n := 3) (emitLoadAbs_len _)
  obtain ⟨cMulL, r26⟩ := codeAt_split (codeAt_reidx 10353 r25 (by omega)) (n := 3) (emitExt5MulAbs_len _)
  obtain ⟨cStL, r27⟩ := codeAt_split (codeAt_reidx 10356 r26 (by omega)) (n := 3) (emitStoreAbs_len _)
  obtain ⟨cBG, r28⟩ := codeAt_split (codeAt_reidx 10359 r27 (by omega)) (n := 60) (by simp)
  obtain ⟨cLdPos, r29⟩ := codeAt_split (codeAt_reidx 10419 r28 (by omega)) (n := 3) (emitLoadAbs_len _)
  obtain ⟨cBne0, r30⟩ := codeAt_split (codeAt_reidx 10422 r29 (by omega)) (n := 5) (emitBneImmSkip_len _ _ _)
  obtain ⟨cAcc0, r31⟩ := codeAt_split (codeAt_reidx 10427 r30 (by omega)) (n := 9) (by simp)
  obtain ⟨cJmpOk, r32⟩ := codeAt_split (codeAt_reidx 10436 r31 (by omega)) (n := 1) rfl
  obtain ⟨cSubP, r33⟩ := codeAt_split (codeAt_reidx 10437 r32 (by omega)) (n := 1) rfl
  obtain ⟨cStP1, r34⟩ := codeAt_split (codeAt_reidx 10438 r33 (by omega)) (n := 5) (emitStoreR0Abs_len _)
  obtain ⟨cAccP, r35⟩ := codeAt_split (codeAt_reidx 10443 r34 (by omega)) (n := 9) (by simp)
  obtain ⟨cAccO, r36⟩ := codeAt_split (codeAt_reidx 10452 r35 (by omega)) (n := 9) (by simp)
  obtain ⟨cUnp, r37⟩ := codeAt_split (codeAt_reidx 10461 r36 (by omega)) (n := 90) (by simp)
  obtain ⟨cNOff, r38⟩ := codeAt_split (codeAt_reidx 10551 r37 (by omega)) (n := 11) (by simp)
  obtain ⟨cNLen, cNd0⟩ := codeAt_split (codeAt_reidx 10562 r38 (by omega)) (n := 11) (by simp)
  have cNd0' := codeAt_reidx 10573 cNd0 (by omega)
  clear hcode hcodeR r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20
    r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35 r36 r37 r38
  intro fuel st0 hpc ⟨hSP0, hOne0, hS0, hShB0, hPos0, hZeta0, hGk0, hActCi0, hLogD0, hShAcc0,
    hPrevI0, hCurI0, hNOff0, hNLen0, hBetaC0, hGammaC0⟩ hrun0
  let Fr : Nat → Prop := fun a =>
    a ≠ Ram.SP ∧ a ≠ sp ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧ a ≠ StdRam.S0 ∧
    a ≠ Hop3ProdRam.zetaPowN ∧
    ¬ (Hop3ProdRam.publics ≤ a ∧ a < Hop3ProdRam.publics + 20) ∧
    ¬ (Hop3ProdRam.t 6 ≤ a ∧ a < Hop3ProdRam.t 15)
  have hFrOf : ∀ {mA mB : Nat → GoldilocksExt5} {addr : Nat} {v : GoldilocksExt5},
      mB = memWrite mA addr v → ¬ Fr addr → MemAgreeOn Fr mA mB := fun hm hnot a ha => by
    rw [hm]; exact memWrite_ne (fun heq => hnot (by rwa [← heq]))
  have hFrAt : ∀ a,
      (a = Ram.CONST_ONE ∨ a = Hop3ProdRam.zeta ∨ a = Hop3ProdRam.t 0 ∨
       a = Hop3ProdRam.t 2 ∨ a = Hop3ProdRam.t 5 ∨
       (Hop3ProdRam.invTwoAdicRoots ≤ a ∧ a < Hop3ProdRam.invTwoAdicRoots + 33) ∨
       (Hop3ProdRam.betaC ≤ a ∧ a < Hop3ProdRam.betaC + 10) ∨
       Hop3ProdRam.circMeta ≤ a) → Fr a := by
    intro a ha
    dsimp only [Fr, Ram.SP, Ram.ARG0, Ram.ARG1, Ram.RET0, StdRam.S0, Hop3ProdRam.zetaPowN,
      Hop3ProdRam.publics, Hop3ProdRam.t, Hop3ProdRam.tBase, Ram.CONST_ONE, Hop3ProdRam.zeta,
      Hop3ProdRam.invTwoAdicRoots, Hop3ProdRam.betaC, Hop3ProdRam.circMeta,
      Ram.CALL_STACK_BASE] at ha hspLo hspHi ⊢
    omega
  have hNotFr : ∀ a,
      (a = Ram.ARG0 ∨ a = Ram.ARG1 ∨ a = Hop3ProdRam.zetaPowN ∨
       (Hop3ProdRam.t 6 ≤ a ∧ a < Hop3ProdRam.t 15)) → ¬ Fr a := by
    intro a ha hfa
    dsimp only [Fr, Ram.SP, Ram.ARG0, Ram.ARG1, Ram.RET0, StdRam.S0, Hop3ProdRam.zetaPowN,
      Hop3ProdRam.publics, Hop3ProdRam.t, Hop3ProdRam.tBase] at ha hfa
    omega
  -- 1. `ci` (`t[6]`) and `k` (`t[7]`):
  have hposNat : (st0.mem (Hop3ProdRam.t 5)).c0.toNat = pos := by
    rw [hPos0]; exact gl_toNat_ofNat_of_lt (cok_lt_ord (by omega))
  obtain ⟨f1, st1, hf1, hs1, hp1, hm1, r1⟩ :=
    exec_loadIdxStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cCi fuel st0 hpc
      (by dsimp only; rw [hposNat]; exact cok_lt_ord (by unfold Hop3ProdRam.shardActCi; omega)) hrun0
  have hm1' : st1.mem = memWrite st0.mem (Hop3ProdRam.t 6) (GoldilocksExt5.embed (Goldilocks.ofNat ci)) := by
    rw [hm1, hposNat, show pos + Hop3ProdRam.shardActCi = Hop3ProdRam.shardActCi + pos by omega, hActCi0]; rfl
  have hFr1 : MemAgreeOn Fr st0.mem st1.mem := hFrOf hm1' (hNotFr _ (by unfold Hop3ProdRam.t; omega))
  obtain ⟨f2, st2, hf2, hs2, hp2, hm2, r2⟩ :=
    exec_addAddrStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) (cok_lt_ord (by decide))
      cIdx f1 st1 hp1 trivial r1
  have hm2' : st2.mem = memWrite st1.mem (Hop3ProdRam.t 7) (GoldilocksExt5.embed (Goldilocks.ofNat (32 * s + pos))) := by
    rw [hm2, hFr1 _ (hFrAt _ (by decide)), hFr1 _ (hFrAt _ (by decide)),
        hPos0, hShB0]; simp only [GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_comm]
  have hFr2 : MemAgreeOn Fr st0.mem st2.mem := memAgreeOn_trans hFr1 (hFrOf hm2' (hNotFr _ (by unfold Hop3ProdRam.t; omega)))
  have hIdxNat : (st2.mem (Hop3ProdRam.t 7)).c0.toNat = 32 * s + pos := by
    rw [hm2', memWrite_same]; exact gl_toNat_ofNat_of_lt (cok_lt_ord (by omega))
  obtain ⟨f3, st3, hf3, hs3, hp3, hm3, r3⟩ :=
    exec_loadIdxStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cK f2 st2 hp2
      (by dsimp only; rw [hIdxNat]; exact cok_lt_ord (by unfold Hop3ProdRam.hdrLogDeg; omega)) r2
  have hm3' : st3.mem = memWrite st2.mem (Hop3ProdRam.t 7) (GoldilocksExt5.embed (Goldilocks.ofNat k)) := by
    have hld : st2.mem (32 * s + pos + Hop3ProdRam.hdrLogDeg) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
      rw [hFr2 _ (hFrAt _ (by unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.circMeta; omega))]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hLogD0
    rw [hm3, hIdxNat, hld]; rfl
  have hFr3 : MemAgreeOn Fr st0.mem st3.mem := memAgreeOn_trans hFr2 (hFrOf hm3' (hNotFr _ (by unfold Hop3ProdRam.t; omega)))
  have hCi3 : st3.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hm3', memWrite_ne (by decide), hm2', memWrite_ne (by decide), hm1', memWrite_same]
  have hK3 : st3.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
    rw [hm3', memWrite_same]
  -- 2. `zeta_pow_n`, `van` (`t[12]`), `inv_van` (`t[8]`):
  obtain ⟨f4, st4, hf4, hs4, hp4, ⟨hm4, _⟩, r4⟩ :=
    exec_copyAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cA0 f3 st3 hp3 trivial r3
  obtain ⟨f5, st5, hf5, hs5, hp5, ⟨hm5, _⟩, r5⟩ :=
    exec_copyR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cA1 f4 st4 hp4 trivial r4
  obtain ⟨f6, st6, hf6, hs6, hp6, hq6, r6⟩ :=
    exec_jal (by have := hsubs.ext5PowOrd; omega) (codeAt_head cJalPow) f5 st5 hp5 trivial r5
  have hFr6 : MemAgreeOn Fr st0.mem st6.mem := by
    have h4 := memAgreeOn_trans hFr3 (hFrOf hm4 (hNotFr _ (by decide)))
    have h5 := memAgreeOn_trans h4 (hFrOf hm5 (hNotFr _ (by decide)))
    rw [hq6]; exact h5
  have hSP6 : st6.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) := by
    rw [hq6, hm5, memWrite_ne (by decide), hm4, memWrite_ne (by decide), hm3', memWrite_ne (by decide),
        hm2', memWrite_ne (by decide), hm1', memWrite_ne (by decide), hSP0]
  obtain ⟨f7, st7, hf7, hs7, hp7, ⟨hSP7, hRet7, hPowFr⟩, r7⟩ :=
    exec_subExt5Pow2 (retPc := 10295) (sp := sp) (k := k) (x := zeta) (cok_lt_ord (by decide)) hsubs.ext5PowOrd
      hspLo hspHi (by omega) hsubs.cExt5Pow2 f6 st6 hp6
      ⟨by rw [hq6], hSP6,
       by rw [hq6, hm5, memWrite_ne (by decide), hm4, memWrite_same,
              hFr3 _ (hFrAt _ (by decide)), hZeta0],
       by rw [hq6, hm5, memWrite_same, hm4, memWrite_ne (by decide), hK3]; rfl⟩ r6
  have hFr7 : MemAgreeOn Fr st0.mem st7.mem := fun a ha =>
    (hPowFr a ⟨ha.1, ha.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1⟩).trans (hFr6 a ha)
  have hCi7 : st7.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hPowFr _ (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Ram.SP Ram.RET0 StdRam.S0 Ram.CALL_STACK_BASE at *; omega),
        hq6, hm5, memWrite_ne (by decide), hm4, memWrite_ne (by decide), hCi3]
  have hK7 : st7.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
    rw [hPowFr _ (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Ram.SP Ram.RET0 StdRam.S0 Ram.CALL_STACK_BASE at *; omega),
        hq6, hm5, memWrite_ne (by decide), hm4, memWrite_ne (by decide), hK3]
  set zpn := fieldPowTwo zeta k
  set van := zpn - GoldilocksExt5.one
  obtain ⟨f8, st8, hf8, hs8, hp8, ⟨hm8, he8⟩, r8⟩ :=
    exec_copyAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cZpn f7 st7 hp7 trivial r7
  obtain ⟨f9, st9, hf9, hs9, hp9, hq9, r9⟩ :=
    exec_emitExt5SubAbs (cok_lt_ord (by decide)) cSub1 f8 st8 hp8 trivial r8
  obtain ⟨f10, st10, hf10, hs10, hp10, hq10, r10⟩ :=
    exec_emitStoreAbs (cok_lt_ord (by decide)) cStVan f9 st9 hp9 trivial r9
  obtain ⟨f11, st11, hf11, hs11, hp11, hq11, r11⟩ :=
    exec_jal (by have := hsubs.ext5InvOrd; omega) (codeAt_head cJalI1) f10 st10 hp10 trivial r10
  have hOne8 : st8.mem Ram.CONST_ONE = GoldilocksExt5.one := by
    rw [hm8, memWrite_ne (by decide), hFr7 _ (hFrAt _ (by decide)), hOne0]
  have he11 : st11.e = van := by
    rw [hq11, hq10, hq9]; dsimp only; rw [he8, hRet7, hOne8]; rfl
  have hm11 : st11.mem = memWrite (memWrite st7.mem Hop3ProdRam.zetaPowN zpn) (Hop3ProdRam.t 12) van := by
    rw [hq11, hq10, hq9]; dsimp only; rw [hOne8, hm8, he8, hRet7]; rfl
  obtain ⟨f12, st12, hf12, hs12, hp12, ⟨_, _, hInvVan, _, hInv1Fr⟩, r12⟩ :=
    exec_subExt5Inv (retPc := 10308) hsubs.failTrap (cok_lt_ord (by decide)) hsubs.cExt5Inv f11 st11 hp11
      ⟨by rw [hq11], by rw [hm11, memWrite_ne (by decide), memWrite_ne (by decide), hFr7 _ (hFrAt _ (by decide)), hOne0]⟩ r11
  rw [he11] at hInvVan
  obtain ⟨f13, st13, hf13, hs13, hp13, ⟨hm13, _⟩, r13⟩ :=
    exec_copyAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cStIv f12 st12 hp12 trivial r12
  have hFr13 : MemAgreeOn Fr st0.mem st13.mem := fun a ha => by
    rw [hm13, memWrite_ne (by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
        hInv1Fr a ⟨by intro h; exact ha.2.2.2.2.2.1 h, ha.2.2.2.2.1⟩,
        hm11, memWrite_ne (by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
        memWrite_ne ha.2.2.2.2.2.2.1, hFr7 a ha]
  -- 3. `is_first` (`t[9]`):
  obtain ⟨f14, st14, hf14, hs14, hp14, hq14, r14⟩ :=
    exec_emitLoadAbs (cok_lt_ord (by decide)) cLdZ1 f13 st13 hp13 trivial r13
  obtain ⟨f15, st15, hf15, hs15, hp15, hq15, r15⟩ :=
    exec_emitExt5SubAbs (cok_lt_ord (by decide)) cSubZ1 f14 st14 hp14 trivial r14
  obtain ⟨f16, st16, hf16, hs16, hp16, hq16, r16⟩ :=
    exec_jal (by have := hsubs.ext5InvOrd; omega) (codeAt_head cJalI2) f15 st15 hp15 trivial r15
  have hOne13 : st13.mem Ram.CONST_ONE = GoldilocksExt5.one :=
    (hFr13 _ (hFrAt _ (by decide))).trans hOne0
  have hZeta13 : st13.mem Hop3ProdRam.zeta = zeta :=
    (hFr13 _ (hFrAt _ (by decide))).trans hZeta0
  have hm16 : st16.mem = st13.mem := by rw [hq16, hq15, hq14]
  have he16 : st16.e = zeta - GoldilocksExt5.one := by
    rw [hq16, hq15, hq14]; dsimp only; rw [hZeta13, hOne13]; rfl
  obtain ⟨f17, st17, hf17, hs17, hp17, ⟨_, _, hInvZ1, _, hInv2Fr⟩, r17⟩ :=
    exec_subExt5Inv (retPc := 10321) hsubs.failTrap (cok_lt_ord (by decide)) hsubs.cExt5Inv f16 st16 hp16
      ⟨by rw [hq16], by rw [hm16, hOne13]⟩ r16
  rw [he16] at hInvZ1
  obtain ⟨f18, st18, hf18, hs18, hp18, hq18, r18⟩ :=
    exec_emitLoadAbs (cok_lt_ord (by decide)) cLdR2 f17 st17 hp17 trivial r17
  obtain ⟨f19, st19, hf19, hs19, hp19, hq19, r19⟩ :=
    exec_emitExt5MulAbs (cok_lt_ord (by decide)) cMulF f18 st18 hp18 trivial r18
  obtain ⟨f20, st20, hf20, hs20, hp20, hq20, r20⟩ :=
    exec_emitStoreAbs (cok_lt_ord (by decide)) cStF f19 st19 hp19 trivial r19
  have hVan17 : st17.mem (Hop3ProdRam.t 12) = van := by
    rw [hInv2Fr _ (by decide), hm16, hm13, memWrite_ne (by decide),
        hInv1Fr _ (by decide), hm11, memWrite_same]
  have hm20 : st20.mem = memWrite st17.mem (Hop3ProdRam.t 9) ((zeta - GoldilocksExt5.one).inv.mul van) := by
    rw [hq20, hq19, hq18]; dsimp only; rw [hInvZ1, hVan17]
  have hFr20 : MemAgreeOn Fr st0.mem st20.mem := fun a ha => by
    rw [hm20, memWrite_ne (by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
        hInv2Fr a ⟨by intro h; exact ha.2.2.2.2.2.1 h, ha.2.2.2.2.1⟩, hm16, hFr13 a ha]
  -- 4. `last` (`t[13]`), `is_trans` (`t[11]`), `is_last` (`t[10]`):
  have hK20 : st20.mem (Hop3ProdRam.t 7) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
    rw [hm20, memWrite_ne (by decide), hInv2Fr _ (by decide), hm16,
        hm13, memWrite_ne (by decide), hInv1Fr _ (by decide), hm11, memWrite_ne (by decide),
        memWrite_ne (by decide), hK7]
  have hKNat20 : (st20.mem (Hop3ProdRam.t 7)).c0.toNat = k := by
    rw [hK20]; exact gl_toNat_ofNat_of_lt (cok_lt_ord (by omega))
  obtain ⟨f21, st21, hf21, hs21, hp21, ⟨_, _, hr021, hm21, _, _⟩, r21⟩ :=
    exec_emitLoadIdx (cok_lt_ord (by decide)) cLdGk f20 st20 hp20
      (by dsimp only; rw [hKNat20]; exact cok_lt_ord (by unfold Hop3ProdRam.invTwoAdicRoots; omega)) r20
  obtain ⟨f22, st22, hf22, hs22, hp22, hq22, r22⟩ :=
    exec_ext5FromR0 (codeAt_head cFrGk) f21 st21 hp21 trivial r21
  obtain ⟨f23, st23, hf23, hs23, hp23, hq23, r23⟩ :=
    exec_emitStoreAbs (cok_lt_ord (by decide)) cStLast f22 st22 hp22 trivial r22
  set lastVal : GoldilocksExt5 := GoldilocksExt5.embed (Goldilocks.twoAdicGenerator k).inv
  have hGk20 : st20.mem (k + Hop3ProdRam.invTwoAdicRoots) = lastVal := by
    rw [show k + Hop3ProdRam.invTwoAdicRoots = Hop3ProdRam.invTwoAdicRoots + k by omega,
        hFr20 _ (hFrAt _ (by unfold Hop3ProdRam.invTwoAdicRoots; omega))]
    exact hGk0
  have hm23 : st23.mem = memWrite st20.mem (Hop3ProdRam.t 13) lastVal := by
    rw [hq23, hq22]; dsimp only; rw [hr021, hm21, hKNat20, hGk20]; rfl
  obtain ⟨f24, st24, hf24, hs24, hp24, hq24, r24⟩ :=
    exec_emitLoadAbs (cok_lt_ord (by decide)) cLdZ2 f23 st23 hp23 trivial r23
  obtain ⟨f25, st25, hf25, hs25, hp25, hq25, r25⟩ :=
    exec_emitExt5SubAbs (cok_lt_ord (by decide)) cSubZ2 f24 st24 hp24 trivial r24
  obtain ⟨f26, st26, hf26, hs26, hp26, hq26, r26⟩ :=
    exec_emitStoreAbs (cok_lt_ord (by decide)) cStTr f25 st25 hp25 trivial r25
  obtain ⟨f27, st27, hf27, hs27, hp27, hq27, r27⟩ :=
    exec_jal (by have := hsubs.ext5InvOrd; omega) (codeAt_head cJalI3) f26 st26 hp26 trivial r26
  have hZeta23 : st23.mem Hop3ProdRam.zeta = zeta := by
    rw [hm23, memWrite_ne (by decide), hFr20 _ (hFrAt _ (by decide)), hZeta0]
  have he27 : st27.e = zeta - lastVal := by
    rw [hq27, hq26, hq25, hq24]; dsimp only; rw [hZeta23, hm23, memWrite_same]; rfl
  have hm27 : st27.mem = memWrite st23.mem (Hop3ProdRam.t 11) (zeta - lastVal) := by
    rw [hq27, hq26, hq25, hq24]; dsimp only; rw [hZeta23, hm23, memWrite_same]; rfl
  obtain ⟨f28, st28, hf28, hs28, hp28, ⟨_, _, hInvZL, _, hInv3Fr⟩, r28⟩ :=
    exec_subExt5Inv (retPc := 10350) hsubs.failTrap (cok_lt_ord (by decide)) hsubs.cExt5Inv f27 st27 hp27
      ⟨by rw [hq27], by rw [hm27, memWrite_ne (by decide), hm23, memWrite_ne (by decide),
        hFr20 _ (hFrAt _ (by decide)), hOne0]⟩ r27
  rw [he27] at hInvZL
  obtain ⟨f29, st29, hf29, hs29, hp29, hq29, r29⟩ :=
    exec_emitLoadAbs (cok_lt_ord (by decide)) cLdR3 f28 st28 hp28 trivial r28
  obtain ⟨f30, st30, hf30, hs30, hp30, hq30, r30⟩ :=
    exec_emitExt5MulAbs (cok_lt_ord (by decide)) cMulL f29 st29 hp29 trivial r29
  obtain ⟨f31, st31, hf31, hs31, hp31, hq31, r31⟩ :=
    exec_emitStoreAbs (cok_lt_ord (by decide)) cStL f30 st30 hp30 trivial r30
  have hVan28 : st28.mem (Hop3ProdRam.t 12) = van := by
    rw [hInv3Fr _ (by decide), hm27, memWrite_ne (by decide), hm23, memWrite_ne (by decide),
        hm20, memWrite_ne (by decide), hVan17]
  have hm31 : st31.mem = memWrite st28.mem (Hop3ProdRam.t 10) ((zeta - lastVal).inv.mul van) := by
    rw [hq31, hq30, hq29]; dsimp only; rw [hInvZL, hVan28]
  have hFr31 : MemAgreeOn Fr st0.mem st31.mem := fun a ha => by
    rw [hm31, memWrite_ne (by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
        hInv3Fr a ⟨by intro h; exact ha.2.2.2.2.2.1 h, ha.2.2.2.2.1⟩,
        hm27, memWrite_ne (by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
        hm23, memWrite_ne (by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
        hFr20 a ha]
  -- 5. Copy `BETA_C`, `GAMMA_C` -> `PUBLICS[0..10]`:
  obtain ⟨f32, st32, hf32, hs32, hp32, ⟨hPubB, hPubG, hBGFr⟩, r32⟩ :=
    exec_copyBetaGamma5 (beta := beta) (gamma := gamma) cBG f31 st31 hp31
      ⟨fun j => (hFr31 _ (hFrAt _ (by unfold Hop3ProdRam.betaC; omega))).trans (hBetaC0 j),
       fun j => (hFr31 _ (hFrAt _ (by unfold Hop3ProdRam.gammaC Hop3ProdRam.betaC; omega))).trans (hGammaC0 j)⟩ r31
  have hFr32 : MemAgreeOn Fr st0.mem st32.mem := fun a ha =>
    (hBGFr a (fun ⟨h1, h2⟩ => ha.2.2.2.2.2.2.2.1 ⟨h1, by omega⟩)).trans (hFr31 a ha)
  -- 6. Compute `acc_in` (`t[12]`):
  obtain ⟨f33, st33, hf33, hs33, hp33, hq33, r33⟩ :=
    exec_emitLoadAbs (cok_lt_ord (by decide)) cLdPos f32 st32 hp32 trivial r32
  obtain ⟨f34, st34, hf34, hs34, r34, hbr⟩ :=
    exec_emitBneImmSkip_split (by decide) (by decide) cBne0 hp33 r33
  have hPos32 : st32.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat pos) :=
    (hFr32 _ (hFrAt _ (by decide))).trans hPos0
  set accIn := if pos = 0 then shardAcc else prevInterm
  have hAccInStep : ∃ (f35 : Nat) (st35 : VmState),
      f35 < f34 ∧ st34.step < st35.step ∧ st35.pc = 10452 ∧
      st35.mem (Hop3ProdRam.t 12) = accIn ∧
      MemAgreeOn (fun a => a ≠ Hop3ProdRam.t 12 ∧ a ≠ Hop3ProdRam.t 13) st32.mem st35.mem ∧
      runMicroVmFuel prog pubIo memSize tape f35 st35 = some true := by
    rcases hbr with ⟨hEq0, hst34⟩ | ⟨hNe0, hst34⟩
    · rw [hq33, hPos32] at hEq0
      have hpos0 : pos = 0 := gl_ofNat_inj_of_lt (cok_lt_ord (by omega)) (cok_lt_ord (by decide)) hEq0
      have hsNat : (st34.mem (Hop3ProdRam.t 0)).c0.toNat = s := by
        rw [hst34, hq33, hFr32 _ (hFrAt _ (by decide)), hS0]
        exact gl_toNat_ofNat_of_lt (cok_lt_ord (by omega))
      obtain ⟨fa, sta, hfa, hsa, hpa, hma, ra⟩ :=
        exec_loadIdxStoreAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cAcc0 f34 st34 (by rw [hst34])
          (by dsimp only; rw [hsNat]; exact cok_lt_ord (by unfold Hop3ProdRam.hdrShardAcc; omega)) r34
      obtain ⟨fb, stb, hfb, hsb, hpb, hqb, rb⟩ :=
        exec_jmp (by decide) (codeAt_head cJmpOk) fa sta hpa trivial ra
      have hAccS : st34.mem (s + Hop3ProdRam.hdrShardAcc) = shardAcc := by
        rw [hst34, hq33, show s + Hop3ProdRam.hdrShardAcc = Hop3ProdRam.hdrShardAcc + s by omega,
            hFr32 _ (hFrAt _ (by unfold Hop3ProdRam.hdrShardAcc Hop3ProdRam.circMeta; omega))]
        exact hShAcc0
      refine ⟨fb, stb, by omega, by omega, hpb, ?_, ?_, rb⟩
      · rw [hqb]; dsimp only; rw [hma, memWrite_same, hsNat, hAccS]; simp [accIn, hpos0]
      · intro a ⟨ha12, _⟩; rw [hqb]; dsimp only; rw [hma, memWrite_ne ha12, hst34, hq33]
    · rw [hq33, hPos32] at hNe0
      have hposPos : pos > 0 := by
        by_contra h0
        have hp0 : pos = 0 := by omega
        exact hNe0 (hp0 ▸ rfl)
      obtain ⟨fa, sta, hfa, hsa, hpa, hqa, ra⟩ :=
        exec_subi 1 (codeAt_head cSubP) f34 st34 (by rw [hst34]) trivial r34
      obtain ⟨fb, stb, hfb, hsb, hpb, hqb, rb⟩ :=
        exec_emitStoreR0Abs (cok_lt_ord (by decide)) cStP1 fa sta hpa trivial ra
      have hsubP : (Goldilocks.ofNat pos).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat (pos - 1) := by
        have hposTN : (Goldilocks.ofNat pos).toNat = pos := gl_toNat_ofNat_of_lt (cok_lt_ord (by omega))
        have h1TN : (Goldilocks.ofNat 1).toNat = 1 := gl_toNat_ofNat_of_lt (cok_lt_ord (by decide))
        have hp1TN : (Goldilocks.ofNat (pos - 1)).toNat = pos - 1 := gl_toNat_ofNat_of_lt (cok_lt_ord (by omega))
        apply gl_eq_of_toNat_eq
        rw [gl_sub_toNat_of_le (by omega), hposTN, h1TN, hp1TN]
      have hmb : stb.mem = memWrite st32.mem (Hop3ProdRam.t 13) (GoldilocksExt5.embed (Goldilocks.ofNat (pos - 1))) := by
        rw [hqb, hqa, hst34, hq33]; dsimp only; rw [hPos32]; simp only [GoldilocksExt5.embed, hsubP]
      have hp1Nat : (stb.mem (Hop3ProdRam.t 13)).c0.toNat = pos - 1 := by
        rw [hmb, memWrite_same]; exact gl_toNat_ofNat_of_lt (cok_lt_ord (by omega))
      obtain ⟨fc, stc, hfc, hsc, hpc', hmc, rc⟩ :=
        exec_loadIdxStoreAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cAccP fb stb hpb
          (by dsimp only; rw [hp1Nat]; exact cok_lt_ord (by unfold Hop3ProdRam.shardInterm; omega)) rb
      have hPrevB : stb.mem (pos - 1 + Hop3ProdRam.shardInterm) = prevInterm := by
        rw [hmb, memWrite_ne (by unfold Hop3ProdRam.shardInterm Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            show pos - 1 + Hop3ProdRam.shardInterm = Hop3ProdRam.shardInterm + (pos - 1) by omega,
            hFr32 _ (hFrAt _ (by unfold Hop3ProdRam.shardInterm Hop3ProdRam.circMeta; omega))]
        exact hPrevI0 hposPos
      refine ⟨fc, stc, by omega, by omega, hpc', ?_, ?_, rc⟩
      · rw [hmc, memWrite_same, hp1Nat, hPrevB]; simp [accIn, show pos ≠ 0 by omega]
      · intro a ⟨ha12, ha13⟩; rw [hmc, memWrite_ne ha12, hmb, memWrite_ne ha13]
  obtain ⟨f35, st35, hf35, hs35, hp35, hAccIn35, hAccFr, r35⟩ := hAccInStep
  have hFr35 : MemAgreeOn Fr st0.mem st35.mem := fun a ha =>
    (hAccFr a ⟨by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega),
      by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega)⟩).trans (hFr32 a ha)
  -- 7. `acc_out` (`t[13]`) & `PUBLICS[10..20]` & node-sweep init (`t[12..14]`):
  have hPosNat35 : (st35.mem (Hop3ProdRam.t 5)).c0.toNat = pos := by
    rw [hFr35 _ (hFrAt _ (by decide)), hPos0]; exact gl_toNat_ofNat_of_lt (cok_lt_ord (by omega))
  obtain ⟨f36, st36, hf36, hs36, hp36, hm36, r36⟩ :=
    exec_loadIdxStoreAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cAccO f35 st35 hp35
      (by dsimp only; rw [hPosNat35]; exact cok_lt_ord (by unfold Hop3ProdRam.shardInterm; omega)) r35
  have hm36' : st36.mem = memWrite st35.mem (Hop3ProdRam.t 13) curInterm := by
    have hCI35 : st35.mem (pos + Hop3ProdRam.shardInterm) = curInterm := by
      rw [show pos + Hop3ProdRam.shardInterm = Hop3ProdRam.shardInterm + pos by omega,
          hFr35 _ (hFrAt _ (by unfold Hop3ProdRam.shardInterm Hop3ProdRam.circMeta; omega))]
      exact hCurI0
    rw [hm36, hPosNat35, hCI35]
  obtain ⟨f37, st37, hf37, hs37, hp37, ⟨hPubIn, hPubOut, hUnpFr⟩, r37⟩ :=
    exec_unpackAcc5 (accIn := accIn) (accOut := curInterm) cUnp f36 st36 hp36
      ⟨by rw [hm36', memWrite_ne (by decide), hAccIn35], by rw [hm36', memWrite_same]⟩ r36
  have hFr37 : MemAgreeOn Fr st0.mem st37.mem := fun a ha => by
    rw [hUnpFr a (fun ⟨h1, h2⟩ => ha.2.2.2.2.2.2.2.1 ⟨by omega, h2⟩),
        hm36', memWrite_ne (by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
        hFr35 a ha]
  have hCi37 : st37.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat ci) := by
    rw [hUnpFr _ (by decide), hm36', memWrite_ne (by decide), hAccFr _ (by decide),
        hBGFr _ (by decide), hm31, memWrite_ne (by decide),
        hInv3Fr _ (by decide), hm27, memWrite_ne (by decide), hm23, memWrite_ne (by decide),
        hm20, memWrite_ne (by decide), hInv2Fr _ (by decide), hm16,
        hm13, memWrite_ne (by decide), hInv1Fr _ (by decide), hm11, memWrite_ne (by decide),
        memWrite_ne (by decide), hCi7]
  have hCiNat37 : (st37.mem (Hop3ProdRam.t 6)).c0.toNat = ci := by
    rw [hCi37]; exact gl_toNat_ofNat_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxCirc at *; omega))
  obtain ⟨f38, st38, hf38, hs38, hp38, hm38, r38⟩ :=
    exec_loadCmStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cNOff f37 st37 hp37
      (by dsimp only; rw [hCiNat37]; exact cok_lt_ord (by unfold Hop3ProdRam.circMeta CmOff.NODE_OFF Hop3ProdRam.maxCirc at *; omega)) r37
  have hm38' : st38.mem = memWrite st37.mem (Hop3ProdRam.t 12) (GoldilocksExt5.embed (Goldilocks.ofNat nodeOff)) := by
    have hno : st37.mem (16 * ci + (Hop3ProdRam.circMeta + CmOff.NODE_OFF)) =
        GoldilocksExt5.embed (Goldilocks.ofNat nodeOff) := by
      rw [show 16 * ci + (Hop3ProdRam.circMeta + CmOff.NODE_OFF) = Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_OFF by omega,
          hFr37 _ (hFrAt _ (by unfold Hop3ProdRam.circMeta CmOff.NODE_OFF; omega))]
      exact hNOff0
    rw [hm38, hCiNat37, hno]; rfl
  have hCiNat38 : (st38.mem (Hop3ProdRam.t 6)).c0.toNat = ci := by
    rw [hm38', memWrite_ne (by decide), hCiNat37]
  obtain ⟨f39, st39, hf39, hs39, hp39, hm39, r39⟩ :=
    exec_loadCmStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cNLen f38 st38 hp38
      (by dsimp only; rw [hCiNat38]; exact cok_lt_ord (by unfold Hop3ProdRam.circMeta CmOff.NODE_LEN Hop3ProdRam.maxCirc at *; omega)) r38
  have hm39' : st39.mem = memWrite st38.mem (Hop3ProdRam.t 13) (GoldilocksExt5.embed (Goldilocks.ofNat nodeLen)) := by
    have hnl : st38.mem (16 * ci + (Hop3ProdRam.circMeta + CmOff.NODE_LEN)) =
        GoldilocksExt5.embed (Goldilocks.ofNat nodeLen) := by
      rw [hm38', memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.NODE_LEN Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          show 16 * ci + (Hop3ProdRam.circMeta + CmOff.NODE_LEN) = Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_LEN by omega,
          hFr37 _ (hFrAt _ (by unfold Hop3ProdRam.circMeta CmOff.NODE_LEN; omega))]
      exact hNLen0
    rw [hm39, hCiNat38, hnl]; rfl
  obtain ⟨f40, st40, hf40, hs40, hp40, ⟨hm40, _⟩, r40⟩ :=
    exec_moviStoreR0Abs (cok_lt_ord (by decide)) cNd0' f39 st39 hp39 trivial r39
  have hTail : ∀ a, a ≠ Hop3ProdRam.t 12 → a ≠ Hop3ProdRam.t 13 → a ≠ Hop3ProdRam.t 14 →
      st40.mem a = st37.mem a := fun a h12 h13 h14 => by
    rw [hm40, memWrite_ne h14, hm39', memWrite_ne h13, hm38', memWrite_ne h12]
  have hMid : ∀ a, ¬ (Hop3ProdRam.publics ≤ a ∧ a < Hop3ProdRam.publics + 20) →
      a ≠ Hop3ProdRam.t 12 → a ≠ Hop3ProdRam.t 13 → a ≠ Hop3ProdRam.t 14 →
      st40.mem a = st31.mem a := fun a hpub h12 h13 h14 => by
    rw [hTail a h12 h13 h14, hUnpFr a (fun ⟨h1, h2⟩ => hpub ⟨by omega, h2⟩),
        hm36', memWrite_ne h13, hAccFr a ⟨h12, h13⟩,
        hBGFr a (fun ⟨h1, h2⟩ => hpub ⟨h1, by omega⟩)]
  refine ⟨f40, st40, by omega, by omega, hp40,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, r40⟩
  · -- SP
    rw [hMid Ram.SP (by decide) (by decide) (by decide) (by decide),
        hm31, memWrite_ne (by decide), hInv3Fr _ (by decide),
        hm27, memWrite_ne (by decide), hm23, memWrite_ne (by decide),
        hm20, memWrite_ne (by decide), hInv2Fr _ (by decide), hm16,
        hm13, memWrite_ne (by decide), hInv1Fr _ (by decide), hm11, memWrite_ne (by decide),
        memWrite_ne (by decide), hSP7]
  · -- t[6] = ci
    rw [hTail _ (by decide) (by decide) (by decide), hCi37]
  · -- t[7] = k
    rw [hMid _ (by decide) (by decide) (by decide) (by decide),
        hm31, memWrite_ne (by decide), hInv3Fr _ (by decide),
        hm27, memWrite_ne (by decide), hm23, memWrite_ne (by decide), hK20]
  · -- zetaPowN
    rw [hMid _ (by decide) (by decide) (by decide) (by decide),
        hm31, memWrite_ne (by decide), hInv3Fr _ (by decide),
        hm27, memWrite_ne (by decide), hm23, memWrite_ne (by decide),
        hm20, memWrite_ne (by decide), hInv2Fr _ (by decide), hm16,
        hm13, memWrite_ne (by decide), hInv1Fr _ (by decide), hm11, memWrite_ne (by decide),
        memWrite_same]
  · -- t[8] = invVanishing
    rw [hMid _ (by decide) (by decide) (by decide) (by decide),
        hm31, memWrite_ne (by decide), hInv3Fr _ (by decide),
        hm27, memWrite_ne (by decide), hm23, memWrite_ne (by decide),
        hm20, memWrite_ne (by decide), hInv2Fr _ (by decide), hm16,
        hm13, memWrite_same, hInvVan]
    simp only [selectorsAt, van, zpn]; rfl
  · -- t[9] = isFirstRow
    rw [hMid _ (by decide) (by decide) (by decide) (by decide),
        hm31, memWrite_ne (by decide), hInv3Fr _ (by decide),
        hm27, memWrite_ne (by decide), hm23, memWrite_ne (by decide),
        hm20, memWrite_same, cok_ext5_mul_comm]
    simp only [selectorsAt, van, zpn]; rfl
  · -- t[10] = isLastRow
    rw [hMid _ (by decide) (by decide) (by decide) (by decide),
        hm31, memWrite_same, cok_ext5_mul_comm]
    simp only [selectorsAt, van, zpn, lastVal]; rfl
  · -- t[11] = isTransition
    rw [hMid _ (by decide) (by decide) (by decide) (by decide),
        hm31, memWrite_ne (by decide), hInv3Fr _ (by decide),
        hm27, memWrite_same]
    simp only [selectorsAt, lastVal]; rfl
  · -- t[12] = nodeOff
    rw [hm40, memWrite_ne (by decide), hm39', memWrite_ne (by decide), hm38', memWrite_same]
  · -- t[13] = nodeLen
    rw [hm40, memWrite_ne (by decide), hm39', memWrite_same]
  · -- t[14] = 0
    rw [hm40, memWrite_same]
  · -- publics[0..20]
    intro j hj
    have hpubTail : st40.mem (Hop3ProdRam.publics + j) = st37.mem (Hop3ProdRam.publics + j) :=
      hTail _ (by unfold Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase; omega)
        (by unfold Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase; omega)
        (by unfold Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase; omega)
    rw [hpubTail]
    by_cases h5 : j < 5
    · rw [hUnpFr _ (by omega), hm36', memWrite_ne (by unfold Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          hAccFr _ ⟨by unfold Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase; omega,
            by unfold Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
      exact (hPubB ⟨j, h5⟩).trans (cok_lookupPublics_getD_beta beta gamma accIn curInterm ⟨j, h5⟩).symm
    · by_cases h10 : j < 10
      · rw [hUnpFr _ (by omega), hm36', memWrite_ne (by unfold Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            hAccFr _ ⟨by unfold Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase; omega,
              by unfold Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩]
        rw [show Hop3ProdRam.publics + j = Hop3ProdRam.publics + 5 + (j - 5) by omega]
        rw [hPubG ⟨j - 5, by omega⟩, ← cok_lookupPublics_getD_gamma beta gamma accIn curInterm ⟨j - 5, by omega⟩]
        congr 1; dsimp only; omega
      · by_cases h15 : j < 15
        · rw [show Hop3ProdRam.publics + j = Hop3ProdRam.publics + 10 + (j - 10) by omega]
          rw [hPubIn ⟨j - 10, by omega⟩, ← cok_lookupPublics_getD_acc beta gamma accIn curInterm ⟨j - 10, by omega⟩]
          congr 1; dsimp only; omega
        · rw [show Hop3ProdRam.publics + j = Hop3ProdRam.publics + 15 + (j - 15) by omega]
          rw [hPubOut ⟨j - 15, by omega⟩, ← cok_lookupPublics_getD_nextAcc beta gamma accIn curInterm ⟨j - 15, by omega⟩]
          congr 1; dsimp only; omega
  · -- Frame
    intro a ha
    rw [hTail a (by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega))
          (by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega))
          (by intro h; exact ha.2.2.2.2.2.2.2.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
        hFr37 a ha]

/-- Helper for 9-way tag dispatch in `p4_cok_nd` (`10602..10638`, `36` instrs). -/
private theorem exec_nd_tag_dispatch {tag : Nat} (htag : tag < 10)
    (hcode : CodeAt prog 10602
      (emitBeqImm 0 10666 ++ emitBeqImm 1 10686 ++ emitBeqImm 2 10790 ++
       emitBeqImm 3 10809 ++ emitBeqImm 4 10816 ++ emitBeqImm 5 10823 ++
       emitBeqImm 6 10830 ++ emitBeqImm 7 10870 ++ emitBeqImm 8 10910)) :
    let target := match tag with
      | 0 => 10666 | 1 => 10686 | 2 => 10790 | 3 => 10809 | 4 => 10816
      | 5 => 10823 | 6 => 10830 | 7 => 10870 | 8 => 10910 | _ => 10638
    ExecLeadsP prog pubIo memSize tape 10602 target
      (fun st => st.r0 = Goldilocks.ofNat tag)
      (fun st0 st1 => st1.mem = st0.mem) := by
  have hR : CodeAt prog 10602
      (emitBeqImm 0 10666 ++ (emitBeqImm 1 10686 ++ (emitBeqImm 2 10790 ++
       (emitBeqImm 3 10809 ++ (emitBeqImm 4 10816 ++ (emitBeqImm 5 10823 ++
        (emitBeqImm 6 10830 ++ (emitBeqImm 7 10870 ++ emitBeqImm 8 10910)))))))) := by
    simpa only [List.append_assoc] using hcode
  obtain ⟨b0, r1⟩ := codeAt_split hR (n := 4) (emitBeqImm_len _ _)
  obtain ⟨b1, r2⟩ := codeAt_split r1 (n := 4) (emitBeqImm_len _ _)
  obtain ⟨b2, r3⟩ := codeAt_split (codeAt_reidx 10610 r2 (by omega)) (n := 4) (emitBeqImm_len _ _)
  obtain ⟨b3, r4⟩ := codeAt_split (codeAt_reidx 10614 r3 (by omega)) (n := 4) (emitBeqImm_len _ _)
  obtain ⟨b4, r5⟩ := codeAt_split (codeAt_reidx 10618 r4 (by omega)) (n := 4) (emitBeqImm_len _ _)
  obtain ⟨b5, r6⟩ := codeAt_split (codeAt_reidx 10622 r5 (by omega)) (n := 4) (emitBeqImm_len _ _)
  obtain ⟨b6, r7⟩ := codeAt_split (codeAt_reidx 10626 r6 (by omega)) (n := 4) (emitBeqImm_len _ _)
  obtain ⟨b7, b8⟩ := codeAt_split (codeAt_reidx 10630 r7 (by omega)) (n := 4) (emitBeqImm_len _ _)
  have b8' := codeAt_reidx 10634 b8 (by omega)
  have hStep : ∀ (pc v tgt : Nat), tgt < Goldilocks.order → v < 10 →
      CodeAt prog pc (emitBeqImm v tgt) →
      ∀ f st, st.pc = pc → st.r0 = Goldilocks.ofNat tag →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      ∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.mem = st.mem ∧
        (if tag = v then st'.pc = tgt else st'.pc = pc + 4 ∧ st'.r0 = Goldilocks.ofNat tag) ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true := by
    intro pc v tgt htgt hv hc f st hp hr0 run
    obtain ⟨f', st', hf', hs', run', hbr⟩ := exec_emitBeqImm_split htgt hc hp run
    rcases hbr with ⟨heq, hst'⟩ | ⟨hne, hst'⟩
    · rw [hr0] at heq
      have htv := gl_ofNat_inj_of_lt (cok_lt_ord (by omega)) (cok_lt_ord (by omega)) heq
      exact ⟨f', st', hf', hs', by rw [hst'], by simp [htv, hst'], run'⟩
    · rw [hr0] at hne
      have htv : tag ≠ v := fun h => hne (by rw [h])
      exact ⟨f', st', hf', hs', by rw [hst'], by simp [htv, hst', hr0], run'⟩
  dsimp only
  intro fuel st0 hpc hr0 hrun0
  obtain ⟨f0, s0, hf0, hs0, hm0, h0, r0⟩ := hStep 10602 0 10666 (by decide) (by decide) b0 fuel st0 hpc hr0 hrun0
  by_cases ht0 : tag = 0
  · subst ht0; exact ⟨f0, s0, hf0, hs0, by simpa using h0, hm0, r0⟩
  simp only [ht0, ↓reduceIte] at h0
  obtain ⟨f1, s1, hf1, hs1, hm1, h1, r1'⟩ := hStep 10606 1 10686 (by decide) (by decide) b1 f0 s0 h0.1 h0.2 r0
  by_cases ht1 : tag = 1
  · subst ht1; exact ⟨f1, s1, by omega, by omega, by simpa using h1, hm1.trans hm0, r1'⟩
  simp only [ht1, ↓reduceIte] at h1
  obtain ⟨f2, s2, hf2, hs2, hm2, h2, r2'⟩ := hStep 10610 2 10790 (by decide) (by decide) b2 f1 s1 h1.1 h1.2 r1'
  by_cases ht2 : tag = 2
  · subst ht2; exact ⟨f2, s2, by omega, by omega, by simpa using h2, by dsimp only; rw [hm2, hm1, hm0], r2'⟩
  simp only [ht2, ↓reduceIte] at h2
  obtain ⟨f3, s3, hf3, hs3, hm3, h3, r3'⟩ := hStep 10614 3 10809 (by decide) (by decide) b3 f2 s2 h2.1 h2.2 r2'
  by_cases ht3 : tag = 3
  · subst ht3; exact ⟨f3, s3, by omega, by omega, by simpa using h3, by dsimp only; rw [hm3, hm2, hm1, hm0], r3'⟩
  simp only [ht3, ↓reduceIte] at h3
  obtain ⟨f4, s4, hf4, hs4, hm4, h4, r4'⟩ := hStep 10618 4 10816 (by decide) (by decide) b4 f3 s3 h3.1 h3.2 r3'
  by_cases ht4 : tag = 4
  · subst ht4; exact ⟨f4, s4, by omega, by omega, by simpa using h4, by dsimp only; rw [hm4, hm3, hm2, hm1, hm0], r4'⟩
  simp only [ht4, ↓reduceIte] at h4
  obtain ⟨f5, s5, hf5, hs5, hm5, h5, r5'⟩ := hStep 10622 5 10823 (by decide) (by decide) b5 f4 s4 h4.1 h4.2 r4'
  by_cases ht5 : tag = 5
  · subst ht5; exact ⟨f5, s5, by omega, by omega, by simpa using h5, by dsimp only; rw [hm5, hm4, hm3, hm2, hm1, hm0], r5'⟩
  simp only [ht5, ↓reduceIte] at h5
  obtain ⟨f6, s6, hf6, hs6, hm6, h6, r6'⟩ := hStep 10626 6 10830 (by decide) (by decide) b6 f5 s5 h5.1 h5.2 r5'
  by_cases ht6 : tag = 6
  · subst ht6; exact ⟨f6, s6, by omega, by omega, by simpa using h6, by dsimp only; rw [hm6, hm5, hm4, hm3, hm2, hm1, hm0], r6'⟩
  simp only [ht6, ↓reduceIte] at h6
  obtain ⟨f7, s7, hf7, hs7, hm7, h7, r7'⟩ := hStep 10630 7 10870 (by decide) (by decide) b7 f6 s6 h6.1 h6.2 r6'
  by_cases ht7 : tag = 7
  · subst ht7; exact ⟨f7, s7, by omega, by omega, by simpa using h7, by dsimp only; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0], r7'⟩
  simp only [ht7, ↓reduceIte] at h7
  obtain ⟨f8, s8, hf8, hs8, hm8, h8, r8'⟩ := hStep 10634 8 10910 (by decide) (by decide) b8' f7 s7 h7.1 h7.2 r7'
  by_cases ht8 : tag = 8
  · subst ht8; exact ⟨f8, s8, by omega, by omega, by simpa using h8, by dsimp only; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0], r8'⟩
  simp only [ht8, ↓reduceIte] at h8
  have ht9 : tag = 9 := by omega
  subst ht9
  exact ⟨f8, s8, by omega, by omega, by simpa using h8.1, by dsimp only; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0], r8'⟩

private def ndBinOpInstrs : Nat → List VmInstr
  | 0 => emitExt5AddAbs (Hop3ProdRam.t 18)
  | 1 => emitExt5SubAbs (Hop3ProdRam.t 18)
  | _ => emitExt5MulAbs (Hop3ProdRam.t 18)

private def ndBinOpVal (va vb : GoldilocksExt5) : Nat → GoldilocksExt5
  | 0 => va.add vb
  | 1 => va.sub vb
  | _ => va.mul vb

/-- Helper for binary node arm (`Add` = 6, `Sub` = 7, `Mul` = 8) at `p4_cn_6/7/8`. -/
private theorem exec_nd_binop {pc a b : Nat} {va vb : GoldilocksExt5} {op : Nat}
    (ha : a < Hop3ProdRam.maxNodes) (hb : b < Hop3ProdRam.maxNodes)
    (hcode : CodeAt prog pc
      (emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
       emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitStoreAbs (Hop3ProdRam.t 18) ++
       emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
       emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++
       ndBinOpInstrs op ++
       emitStoreAbs (Hop3ProdRam.t 16))) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 39)
      (fun st =>
        (st.mem (Hop3ProdRam.t 15)).c1 = Goldilocks.ofNat a ∧
        (st.mem (Hop3ProdRam.t 15)).c2 = Goldilocks.ofNat b ∧
        st.mem (Hop3ProdRam.nodeH + a) = va ∧
        st.mem (Hop3ProdRam.nodeH + b) = vb)
      (fun st0 st1 =>
        st1.mem (Hop3ProdRam.t 16) = ndBinOpVal va vb op ∧
        MemAgreeOn (fun x => x ≠ Hop3ProdRam.t 16 ∧ x ≠ Hop3ProdRam.t 17 ∧ x ≠ Hop3ProdRam.t 18) st0.mem st1.mem) := by
  have hOpLen : (ndBinOpInstrs op).length = 3 := by
    cases op with | zero => exact emitExt5AddAbs_len _ | succ op' => cases op' with | zero => exact emitExt5SubAbs_len _ | succ _ => exact emitExt5MulAbs_len _
  have hR : CodeAt prog pc
      ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17)) ++
       ((emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitStoreAbs (Hop3ProdRam.t 18)) ++
        ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 17)) ++
         (emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++
          (ndBinOpInstrs op ++ emitStoreAbs (Hop3ProdRam.t 16)))))) := by
    simpa only [List.append_assoc] using hcode
  obtain ⟨cU2, r1⟩ := codeAt_split hR (n := 9) (by simp)
  obtain ⟨cLd2, r2⟩ := codeAt_split r1 (n := 9) (by simp)
  obtain ⟨cU1, r3⟩ := codeAt_split (codeAt_reidx (pc + 18) r2 (by omega)) (n := 9) (by simp)
  obtain ⟨cLd1, r4⟩ := codeAt_split (codeAt_reidx (pc + 27) r3 (by omega)) (n := 6) (emitLoadIdx_len _ _)
  obtain ⟨cOp, cSt⟩ := codeAt_split (codeAt_reidx (pc + 33) r4 (by omega)) (n := 3) hOpLen
  intro fuel st0 hpc ⟨hc1, hc2, hNa, hNb⟩ hrun0
  obtain ⟨f1, st1, hf1, hs1, hp1, hm1, r1'⟩ :=
    exec_unpackLimbTo (cok_lt_ord (by decide)) (by decide) (cok_lt_ord (by decide)) cU2 fuel st0 hpc trivial hrun0
  have hbNat : (st1.mem (Hop3ProdRam.t 17)).c0.toNat = b := by
    rw [hm1, memWrite_same]; dsimp only [GoldilocksExt5.embed, ext5GetLimb]; rw [hc2]
    exact gl_toNat_ofNat_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxNodes at *; omega))
  obtain ⟨f2, st2, hf2, hs2, hp2, hm2, r2'⟩ :=
    exec_loadIdxStoreAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cLd2 f1 st1 hp1
      (by dsimp only; rw [hbNat]; exact cok_lt_ord (by unfold Hop3ProdRam.nodeH Hop3ProdRam.maxNodes at *; omega)) r1'
  have hm2' : st2.mem = memWrite st1.mem (Hop3ProdRam.t 18) vb := by
    rw [hm2, hbNat, show b + Hop3ProdRam.nodeH = Hop3ProdRam.nodeH + b by omega,
        hm1, memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega), hNb]
  obtain ⟨f3, st3, hf3, hs3, hp3, hm3, r3'⟩ :=
    exec_unpackLimbTo (cok_lt_ord (by decide)) (by decide) (cok_lt_ord (by decide)) cU1 f2 st2 (by omega) trivial r2'
  have haNat : (st3.mem (Hop3ProdRam.t 17)).c0.toNat = a := by
    rw [hm3, memWrite_same, hm2', memWrite_ne (by decide), hm1, memWrite_ne (by decide)]
    dsimp only [GoldilocksExt5.embed, ext5GetLimb]; rw [hc1]
    exact gl_toNat_ofNat_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxNodes at *; omega))
  obtain ⟨f4, st4, hf4, hs4, hp4, ⟨_, he4, _, hm4, _, _⟩, r4'⟩ :=
    exec_emitLoadIdx (cok_lt_ord (by decide)) cLd1 f3 st3 hp3
      (by dsimp only; rw [haNat]; exact cok_lt_ord (by unfold Hop3ProdRam.nodeH Hop3ProdRam.maxNodes at *; omega)) r3'
  have he4' : st4.e = va := by
    rw [he4, haNat, show a + Hop3ProdRam.nodeH = Hop3ProdRam.nodeH + a by omega,
        hm3, memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        hm2', memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        hm1, memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega), hNa]
  have hVb4 : st4.mem (Hop3ProdRam.t 18) = vb := by
    rw [hm4, hm3, memWrite_ne (by decide), hm2', memWrite_same]
  have hOpStep : ∃ f5 st5, f5 < f4 ∧ st4.step < st5.step ∧ st5.pc = pc + 36 ∧
      st5.mem = st4.mem ∧
      st5.e = ndBinOpVal va vb op ∧
      runMicroVmFuel prog pubIo memSize tape f5 st5 = some true := by
    cases op with
    | zero =>
      obtain ⟨f5, st5, hf5, hs5, hp5, hq5, r5⟩ := exec_emitExt5AddAbs (cok_lt_ord (by decide)) cOp f4 st4 (by omega) trivial r4'
      exact ⟨f5, st5, hf5, hs5, by omega, by rw [hq5], by rw [hq5]; dsimp only; rw [he4', hVb4]; rfl, r5⟩
    | succ op' =>
      cases op' with
      | zero =>
        obtain ⟨f5, st5, hf5, hs5, hp5, hq5, r5⟩ := exec_emitExt5SubAbs (cok_lt_ord (by decide)) cOp f4 st4 (by omega) trivial r4'
        exact ⟨f5, st5, hf5, hs5, by omega, by rw [hq5], by rw [hq5]; dsimp only; rw [he4', hVb4]; rfl, r5⟩
      | succ _ =>
        obtain ⟨f5, st5, hf5, hs5, hp5, hq5, r5⟩ := exec_emitExt5MulAbs (cok_lt_ord (by decide)) cOp f4 st4 (by omega) trivial r4'
        exact ⟨f5, st5, hf5, hs5, by omega, by rw [hq5], by rw [hq5]; dsimp only; rw [he4', hVb4]; rfl, r5⟩
  obtain ⟨f5, st5, hf5, hs5, hp5, hm5, he5, r5'⟩ := hOpStep
  obtain ⟨f6, st6, hf6, hs6, hp6, hq6, r6'⟩ :=
    exec_emitStoreAbs (cok_lt_ord (by decide)) (codeAt_reidx (pc + 36) cSt (by omega)) f5 st5 hp5 trivial r5'
  refine ⟨f6, st6, by omega, by omega, by omega, ⟨by rw [hq6]; dsimp only; rw [memWrite_same, he5], ?_⟩, r6'⟩
  intro x ⟨hx16, hx17, hx18⟩
  rw [hq6]; dsimp only
  rw [memWrite_ne hx16, hm5, hm4, hm3, memWrite_ne hx17, hm2', memWrite_ne hx18, hm1, memWrite_ne hx17]

private def CokNodeWf (c : Circuit Goldilocks) (i : Nat) : Node Goldilocks → Prop
  | .const _ => True
  | .var col =>
    match col.source with
    | .preprocessed => col.index < c.preprocessedWidth
    | .main => col.index < c.mainWidth
    | .stage2 => col.index < c.stage2Width
  | .pub idx => idx < 20
  | .isFirstRow | .isLastRow | .isTransition => True
  | .add a b | .sub a b | .mul a b => a < i ∧ b < i
  | .neg a => a < i

/-- **Certified Node DAG Sweep (`10579 → 10970`, `391` instrs):**
Evaluates every node `0 .. c.graph.nodes.size - 1` into `NODE_H[0 .. node_len]`, proving exact
elementwise equality with `Cryptix.CertiFRI.Stark.Graph.sweep c.graph view`, while preserving
all memory outside `t[14..20)` and `NODE_H[0 .. node_len)`! -/
theorem exec_p4CokNodes {fri : FriParams} {ci pos lkpPref userMax : Nat}
    {c : Circuit Goldilocks} {prepIdxOpt : Option Nat}
    {prepRows s1Rows s2Rows : Array (Array GoldilocksExt5)} {qRow : Array GoldilocksExt5}
    {view : RowValues GoldilocksExt5}
    (hpos : pos < Hop3ProdRam.maxCirc)
    (hwf : CircuitGraphWf c)
    (hView :
      view.preprocessed = prepRows.getD 0 #[] ∧
      view.preprocessedNext = prepRows.getD 1 #[] ∧
      view.main = s1Rows.getD 0 #[] ∧
      view.mainNext = s1Rows.getD 1 #[] ∧
      view.stage2 = s2Rows.getD 0 #[] ∧
      view.stage2Next = s2Rows.getD 1 #[])
    (hcode : CodeAt prog 10579 emitP4CokNodes) :
    ExecLeadsP prog pubIo memSize tape 10579 10970
      (fun st =>
        Hop3CircuitRamInv st.mem fri ci c prepIdxOpt lkpPref userMax ∧
        CircuitOpenedRamInv st.mem pos c prepIdxOpt.isSome prepRows s1Rows s2Rows qRow ∧
        st.mem Ram.CONST_ZERO = GoldilocksExt5.zero ∧
        st.mem (Hop3ProdRam.t 5) = GoldilocksExt5.embed (Goldilocks.ofNat pos) ∧
        st.mem (Hop3ProdRam.t 9) = view.isFirstRow ∧
        st.mem (Hop3ProdRam.t 10) = view.isLastRow ∧
        st.mem (Hop3ProdRam.t 11) = view.isTransition ∧
        st.mem (Hop3ProdRam.t 12) = GoldilocksExt5.embed (Goldilocks.ofNat (circNodeOff st.mem ci)) ∧
        st.mem (Hop3ProdRam.t 13) = GoldilocksExt5.embed (Goldilocks.ofNat c.graph.nodes.size) ∧
        st.mem (Hop3ProdRam.t 14) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        (∀ j < 20, st.mem (Hop3ProdRam.publics + j) = view.publics.getD j 0))
      (fun st0 st1 =>
        (∀ i < c.graph.nodes.size, st1.mem (Hop3ProdRam.nodeH + i) = (c.graph.sweep view).getD i 0) ∧
        MemAgreeOn (fun a =>
          ¬ (Hop3ProdRam.t 14 ≤ a ∧ a < Hop3ProdRam.t 20) ∧
          ¬ (Hop3ProdRam.nodeH ≤ a ∧ a < Hop3ProdRam.nodeH + c.graph.nodes.size)) st0.mem st1.mem) := by
  -- Peel `emitP4CokNodes` into all arms in `O(1)` time:
  have hcodeR : CodeAt prog 10579 (
      (emitLoadAbs (Hop3ProdRam.t 13) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 14) ++ [insBeq 2 10970]) ++
      ((emitLoadAbs (Hop3ProdRam.t 12) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 14) ++
        [insAddR 2, insAddi Hop3ProdRam.nodeMeta, insMovFromR0 1, insLoadMem 0] ++
        emitStoreAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 0]) ++
       ((emitBeqImm 0 10666 ++ emitBeqImm 1 10686 ++ emitBeqImm 2 10790 ++
         emitBeqImm 3 10809 ++ emitBeqImm 4 10816 ++ emitBeqImm 5 10823 ++
         emitBeqImm 6 10830 ++ emitBeqImm 7 10870 ++ emitBeqImm 8 10910) ++
        ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++
          emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 16) ++ emitStoreAbs (Hop3ProdRam.t 17) ++
          emitLoadAbs Ram.CONST_ZERO ++ emitExt5SubAbs (Hop3ProdRam.t 17) ++
          emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
         ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++
           emitLoadIdx Hop3ProdRam.constPool (Hop3ProdRam.t 16) ++ [insExt5FromR0] ++
           emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
          ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitBeqImm 0 10710 ++ emitBeqImm 1 10722 ++
            emitLoadIdx Hop3ProdRam.actS2Mat (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++ [insJmp 10733] ++
            emitLoadIdx Hop3ProdRam.actPrepMat (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++ [insJmp 10733] ++
            emitLoadIdx Hop3ProdRam.actS1Mat (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++
            emitLoadIdx Hop3ProdRam.matW (Hop3ProdRam.t 16) ++ [insMovFromR0 2] ++
            emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 2, insMulR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
            emitLoadIdx Hop3ProdRam.matClOff (Hop3ProdRam.t 16) ++ [insMovFromR0 2] ++
            emitLoadAbs (Hop3ProdRam.t 17) ++ [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
            emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 3, insMovFromR0 2] ++
            emitLoadAbs (Hop3ProdRam.t 17) ++ [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
            emitLoadIdx Hop3ProdRam.claimedVals (Hop3ProdRam.t 17) ++ emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
           ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 16) ++
             emitLoadIdx Hop3ProdRam.publics (Hop3ProdRam.t 16) ++ emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
            ((emitLoadAbs (Hop3ProdRam.t 9) ++ emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
             ((emitLoadAbs (Hop3ProdRam.t 10) ++ emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
              ((emitLoadAbs (Hop3ProdRam.t 11) ++ emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
               ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
                 emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitStoreAbs (Hop3ProdRam.t 18) ++
                 emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
                 emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitExt5AddAbs (Hop3ProdRam.t 18) ++
                 emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
                ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
                  emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitStoreAbs (Hop3ProdRam.t 18) ++
                  emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
                  emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitExt5SubAbs (Hop3ProdRam.t 18) ++
                  emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]) ++
                 ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 2] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
                   emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitStoreAbs (Hop3ProdRam.t 18) ++
                   emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 17) ++
                   emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 17) ++ emitExt5MulAbs (Hop3ProdRam.t 18) ++
                   emitStoreAbs (Hop3ProdRam.t 16)) ++
                  (emitStoreIdxFrom Hop3ProdRam.nodeH (Hop3ProdRam.t 14) (Hop3ProdRam.t 16) ++
                   (emitLoadAbs (Hop3ProdRam.t 14) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 14) ++ [insJmp 10579]))))))))))))))) := by
    convert hcode using 1; simp only [emitP4CokNodes, List.append_assoc]
  obtain ⟨cGuard, r1⟩ := codeAt_split hcodeR (n := 8) (by simp)
  obtain ⟨cFetch, r2⟩ := codeAt_split r1 (n := 15) (by simp)
  obtain ⟨cDisp, r3⟩ := codeAt_split (codeAt_reidx 10602 r2 (by omega)) (n := 36) (by simp)
  obtain ⟨cNeg, r4⟩ := codeAt_split (codeAt_reidx 10638 r3 (by omega)) (n := 28) (by simp)
  obtain ⟨cConst, r5⟩ := codeAt_split (codeAt_reidx 10666 r4 (by omega)) (n := 20) (by simp)
  obtain ⟨cVar, r6⟩ := codeAt_split (codeAt_reidx 10686 r5 (by omega)) (n := 104) (by simp)
  obtain ⟨cPub, r7⟩ := codeAt_split (codeAt_reidx 10790 r6 (by omega)) (n := 19) (by simp)
  obtain ⟨cSel3, r8⟩ := codeAt_split (codeAt_reidx 10809 r7 (by omega)) (n := 7) (by simp)
  obtain ⟨cSel4, r9⟩ := codeAt_split (codeAt_reidx 10816 r8 (by omega)) (n := 7) (by simp)
  obtain ⟨cSel5, r10⟩ := codeAt_split (codeAt_reidx 10823 r9 (by omega)) (n := 7) (by simp)
  obtain ⟨cAdd, r11⟩ := codeAt_split (codeAt_reidx 10830 r10 (by omega)) (n := 40) (by simp)
  obtain ⟨cSub, r12⟩ := codeAt_split (codeAt_reidx 10870 r11 (by omega)) (n := 40) (by simp)
  obtain ⟨cMul, cStore⟩ := codeAt_split (codeAt_reidx 10910 r12 (by omega)) (n := 39) (by simp)
  have cStore' := codeAt_reidx 10949 cStore (by omega)
  clear hcode hcodeR r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  intro fuel st0 hpc ⟨hCirc0, hOpen0, hZero0, hPos0, hFst0, hLst0, hTr0, hNOff0, hNLen0, hI0, hPubs0⟩ hrun0
  set nOff := circNodeOff st0.mem ci
  set nLen := c.graph.nodes.size
  have hBound : nOff + nLen ≤ Hop3ProdRam.maxNodes := hCirc0.nodeOff_bound
  let Frame : Nat → Prop := fun a =>
    ¬ (Hop3ProdRam.t 14 ≤ a ∧ a < Hop3ProdRam.t 20) ∧
    ¬ (Hop3ProdRam.nodeH ≤ a ∧ a < Hop3ProdRam.nodeH + nLen)
  have hFrameAt : ∀ a, (a < Hop3ProdRam.t 14 ∨ (Hop3ProdRam.t 20 ≤ a ∧ a < Hop3ProdRam.nodeH)) → Frame a := by
    intro a ha
    unfold Frame Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeH at ha ⊢
    omega
  let Inv : Nat → VmState → Prop := fun i st =>
    i ≤ nLen ∧
    st.mem (Hop3ProdRam.t 14) = GoldilocksExt5.embed (Goldilocks.ofNat i) ∧
    (∀ j < i, st.mem (Hop3ProdRam.nodeH + j) = (sweepPrefix c.graph.nodes view i).getD j 0) ∧
    MemAgreeOn Frame st0.mem st.mem
  -- Prove by induction on `rem = nLen - i` that loop terminates at `10970`:
  have hLoop : ∀ (rem i : Nat), i + rem = nLen →
      ExecLeadsP prog pubIo memSize tape 10579 10970 (Inv i)
        (fun _ stEnd =>
          (∀ j < nLen, stEnd.mem (Hop3ProdRam.nodeH + j) = (sweepPrefix c.graph.nodes view nLen).getD j 0) ∧
          MemAgreeOn Frame st0.mem stEnd.mem) := by
    intro rem
    induction rem with
    | zero =>
      intro i hi f st hp ⟨_, hTi, hPref, hFr⟩ run
      have hiEq : i = nLen := by omega
      subst hiEq
      have hT13 : st.mem (Hop3ProdRam.t 13) = GoldilocksExt5.embed (Goldilocks.ofNat nLen) :=
        (hFr _ (hFrameAt _ (by decide))).trans hNLen0
      obtain ⟨fg, stg, hfg, hsg, hmg, rung, hbr⟩ :=
        exec_guardBeq (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) (by decide) cGuard hp run
      rcases hbr with ⟨_, hpcg⟩ | ⟨hne, _⟩
      · exact ⟨fg, stg, hfg, hsg, hpcg, ⟨fun j hj => by rw [hmg]; exact hPref j hj,
          fun a ha => by rw [hmg, hFr a ha]⟩, rung⟩
      · rw [hTi, hT13] at hne; exact False.elim (hne rfl)
    | succ rem ih =>
      intro i hi f st hp ⟨_, hTi, hPref, hFr⟩ run
      have hiLt : i < nLen := by omega
      have hT12 : st.mem (Hop3ProdRam.t 12) = GoldilocksExt5.embed (Goldilocks.ofNat nOff) :=
        (hFr _ (hFrameAt _ (by decide))).trans hNOff0
      have hT13 : st.mem (Hop3ProdRam.t 13) = GoldilocksExt5.embed (Goldilocks.ofNat nLen) :=
        (hFr _ (hFrameAt _ (by decide))).trans hNLen0
      obtain ⟨fg, stg, hfg, hsg, hmg, rung, hbr⟩ :=
        exec_guardBeq (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) (by decide) cGuard hp run
      rcases hbr with ⟨heq, _⟩ | ⟨_, hpcg⟩
      · rw [hTi, hT13] at heq
        have := gl_ofNat_inj_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxNodes at *; omega))
          (cok_lt_ord (by unfold Hop3ProdRam.maxNodes at *; omega)) heq
        omega
      -- Fetch packed node `NODE_META[nOff + i]` -> `t[15]` and tag -> `r0`:
      have hFetchR : CodeAt prog 10587 (emitLoadAbs (Hop3ProdRam.t 12) ++ ([insMovFromR0 2] ++
          (emitLoadAbs (Hop3ProdRam.t 14) ++ ([insAddR 2, insAddi Hop3ProdRam.nodeMeta, insMovFromR0 1, insLoadMem 0] ++
           (emitStoreAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 0]))))) := by
        simpa only [List.append_assoc] using cFetch
      obtain ⟨cF0, rf1⟩ := codeAt_split hFetchR (n := 3) (emitLoadAbs_len _)
      obtain ⟨cF1, rf2⟩ := codeAt_split rf1 (n := 1) rfl
      obtain ⟨cF2, rf3⟩ := codeAt_split (codeAt_reidx 10591 rf2 (by omega)) (n := 3) (emitLoadAbs_len _)
      obtain ⟨cF3, rf4⟩ := codeAt_split (codeAt_reidx 10594 rf3 (by omega)) (n := 4) rfl
      obtain ⟨cF4, cF5⟩ := codeAt_split (codeAt_reidx 10598 rf4 (by omega)) (n := 3) (emitStoreAbs_len _)
      obtain ⟨fa0, sa0, hfa0, hsa0, hpa0, hqa0, ra0⟩ := exec_emitLoadAbs (cok_lt_ord (by decide)) cF0 fg stg hpcg trivial rung
      obtain ⟨fa1, sa1, hfa1, hsa1, hpa1, hqa1, ra1⟩ := exec_movFromR0 2 (by decide) (codeAt_head cF1) fa0 sa0 hpa0 trivial ra0
      obtain ⟨fa2, sa2, hfa2, hsa2, hpa2, hqa2, ra2⟩ := exec_emitLoadAbs (cok_lt_ord (by decide)) cF2 fa1 sa1 (by omega) trivial ra1
      obtain ⟨fa3, sa3, hfa3, hsa3, hpa3, hqa3, ra3⟩ := exec_addR 2 (by decide) (codeAt_head cF3) fa2 sa2 hpa2 trivial ra2
      obtain ⟨fa4, sa4, hfa4, hsa4, hpa4, hqa4, ra4⟩ := exec_addi Hop3ProdRam.nodeMeta (codeAt_head (codeAt_tail cF3)) fa3 sa3 hpa3 trivial ra3
      obtain ⟨fa5, sa5, hfa5, hsa5, hpa5, hqa5, ra5⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail cF3))) fa4 sa4 hpa4 trivial ra4
      obtain ⟨fa6, sa6, hfa6, hsa6, hpa6, ⟨_, hqa6⟩, ra6⟩ :=
        exec_loadMem (off := 0) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail cF3)))) fa5 sa5 hpa5 trivial ra5
      obtain ⟨fa7, sa7, hfa7, hsa7, hpa7, hqa7, ra7⟩ := exec_emitStoreAbs (cok_lt_ord (by decide)) cF4 fa6 sa6 (by omega) trivial ra6
      obtain ⟨fa8, sa8, hfa8, hsa8, hpa8, hqa8, ra8⟩ := exec_ext5GetLimb 0 (by decide) (codeAt_head cF5) fa7 sa7 hpa7 trivial ra7
      set nd := c.graph.nodes[i]'hiLt
      set cellNd := st0.mem (Hop3ProdRam.nodeMeta + nOff + i)
      obtain ⟨degNd, hNdCell0⟩ := hCirc0.nodes_ok i hiLt
      have hNdCell : NodeCellOk st0.mem cellNd nd degNd := hNdCell0
      have hNdWf : CokNodeWf c i nd := hwf.nodes_wf i hiLt
      have hNdAddr : (((((Goldilocks.ofNat i).add (Goldilocks.ofNat nOff)).add
          (Goldilocks.ofNat Hop3ProdRam.nodeMeta))).add (Goldilocks.ofNat 0)).toNat =
          Hop3ProdRam.nodeMeta + nOff + i := by
        rw [gl_add_ofNat_eq, gl_add_ofNat_eq, cok_add0_toNat (cok_lt_ord (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.maxNodes at *; omega))]
        omega
      have hCellSt : st.mem (Hop3ProdRam.nodeMeta + nOff + i) = cellNd :=
        hFr _ (by unfold Frame Hop3ProdRam.nodeMeta Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeH Hop3ProdRam.maxNodes at *; omega)
      have hsa8 : sa8.mem = memWrite st.mem (Hop3ProdRam.t 15) cellNd ∧ sa8.r0 = cellNd.c0 := by
        rw [hqa8, hqa7, hqa6, hqa5, hqa4, hqa3, hqa2, hqa1, hqa0]
        simp only [VmState.setReg, VmState.getReg, hmg, hT12, hTi, GoldilocksExt5.embed, hNdAddr, hCellSt, ext5GetLimb, and_self]
      -- Dispatch on `nd` to land at `p4_cn_store = 10949` with `t[16] = evalNode view (sweepPrefix ... i) nd`:
      set evalVal := evalNode (F := Goldilocks) view (sweepPrefix c.graph.nodes view i) nd
      have hArm : ∃ (fb : Nat) (sb : VmState),
          fb < fa8 ∧ sa8.step < sb.step ∧ sb.pc = 10949 ∧
          sb.mem (Hop3ProdRam.t 16) = evalVal ∧
          MemAgreeOn (fun a => ¬ (Hop3ProdRam.t 15 ≤ a ∧ a < Hop3ProdRam.t 19)) st.mem sb.mem ∧
          runMicroVmFuel prog pubIo memSize tape fb sb = some true := by
        cases hndEq : nd with
        | const a =>
          rw [hndEq] at hNdCell
          obtain ⟨_, _, hc0, cidx, hcidx, hc1, hConstA⟩ := hNdCell
          obtain ⟨fd, sd, hfd, hsd, hpd, hmd, rd⟩ :=
            exec_nd_tag_dispatch (tag := 0) (by decide) cDisp fa8 sa8 hpa8 (by dsimp only; rw [hsa8.2, hc0]) ra8
          have hCR : CodeAt prog 10666 ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 16)) ++
              (emitLoadIdx Hop3ProdRam.constPool (Hop3ProdRam.t 16) ++ ([insExt5FromR0] ++ (emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949])))) := by
            simpa only [List.append_assoc] using cConst
          obtain ⟨cc0, rc1⟩ := codeAt_split hCR (n := 9) (by simp)
          obtain ⟨cc1, rc2⟩ := codeAt_split rc1 (n := 6) (emitLoadIdx_len _ _)
          obtain ⟨cc2, rc3⟩ := codeAt_split (codeAt_reidx 10681 rc2 (by omega)) (n := 1) rfl
          obtain ⟨cc3, cc4⟩ := codeAt_split (codeAt_reidx 10682 rc3 (by omega)) (n := 3) (emitStoreAbs_len _)
          obtain ⟨fb1, sb1, hfb1, hsb1, hpb1, hmb1, rb1⟩ :=
            exec_unpackLimbTo (cok_lt_ord (by decide)) (by decide) (cok_lt_ord (by decide)) cc0 fd sd hpd trivial rd
          have hcidxNat : (sb1.mem (Hop3ProdRam.t 16)).c0.toNat = cidx := by
            rw [hmb1, memWrite_same, hmd, hsa8.1, memWrite_same]; dsimp only [GoldilocksExt5.embed, ext5GetLimb]; rw [hc1]
            exact gl_toNat_ofNat_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxConsts at *; omega))
          obtain ⟨fb2, sb2, hfb2, hsb2, hpb2, ⟨_, _, hr0b2, hmb2, _, _⟩, rb2⟩ :=
            exec_emitLoadIdx (cok_lt_ord (by decide)) cc1 fb1 sb1 hpb1
              (by dsimp only; rw [hcidxNat]; exact cok_lt_ord (by unfold Hop3ProdRam.constPool Hop3ProdRam.maxConsts at *; omega)) rb1
          obtain ⟨fb3, sb3, hfb3, hsb3, hpb3, hqb3, rb3⟩ := exec_ext5FromR0 (codeAt_head cc2) fb2 sb2 (by omega) trivial rb2
          obtain ⟨fb4, sb4, hfb4, hsb4, hpb4, hqb4, rb4⟩ := exec_emitStoreAbs (cok_lt_ord (by decide)) cc3 fb3 sb3 hpb3 trivial rb3
          obtain ⟨fb5, sb5, hfb5, hsb5, hpb5, hqb5, rb5⟩ := exec_jmp (by decide) (codeAt_head cc4) fb4 sb4 hpb4 trivial rb4
          have hPool : (sb1.mem (cidx + Hop3ProdRam.constPool)).c0 = a := by
            rw [hmb1, memWrite_ne (by unfold Hop3ProdRam.constPool Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.constPool Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                show cidx + Hop3ProdRam.constPool = Hop3ProdRam.constPool + cidx by omega,
                hFr _ (by unfold Frame Hop3ProdRam.constPool Hop3ProdRam.maxConsts Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeH at *; omega)]
            exact hConstA
          refine ⟨fb5, sb5, by omega, by omega, hpb5, ?_, ?_, rb5⟩
          · rw [hqb5, hqb4]; dsimp only; rw [memWrite_same, hqb3]; dsimp only; rw [hr0b2, hcidxNat, hPool]; simp [evalVal, hndEq, evalNode, ExtensionOps.embed]
          · intro x hx
            rw [hqb5, hqb4]; dsimp only
            rw [memWrite_ne (by unfold Hop3ProdRam.t at *; omega), hqb3]; dsimp only
            rw [hmb2, hmb1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega), hmd, hsa8.1,
                memWrite_ne (by unfold Hop3ProdRam.t at *; omega)]
        | var col =>
          rw [hndEq] at hNdCell hNdWf
          dsimp only [CokNodeWf] at hNdWf
          obtain ⟨_, _, hc0, hc1, hc2, hc3, hColLt⟩ := hNdCell
          obtain ⟨fd, sd, hfd, hsd, hpd, hmd, rd⟩ :=
            exec_nd_tag_dispatch (tag := 1) (by decide) cDisp fa8 sa8 hpa8 (by dsimp only; rw [hsa8.2, hc0]) ra8
          have hVR : CodeAt prog 10686 (
              emitLoadAbs (Hop3ProdRam.t 15) ++ ([insExt5GetLimb 1] ++
              (emitBeqImm 0 10710 ++ (emitBeqImm 1 10722 ++
               ((emitLoadIdx Hop3ProdRam.actS2Mat (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 16)) ++
                ([insJmp 10733] ++
                 ((emitLoadIdx Hop3ProdRam.actPrepMat (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 16)) ++
                  ([insJmp 10733] ++
                   ((emitLoadIdx Hop3ProdRam.actS1Mat (Hop3ProdRam.t 5) ++ emitStoreR0Abs (Hop3ProdRam.t 16)) ++
                    (emitLoadIdx Hop3ProdRam.matW (Hop3ProdRam.t 16) ++ ([insMovFromR0 2] ++
                     (emitLoadAbs (Hop3ProdRam.t 15) ++ ([insExt5GetLimb 2, insMulR 2] ++
                      (emitStoreR0Abs (Hop3ProdRam.t 17) ++
                       (emitLoadIdx Hop3ProdRam.matClOff (Hop3ProdRam.t 16) ++ ([insMovFromR0 2] ++
                        (emitLoadAbs (Hop3ProdRam.t 17) ++ ([insAddR 2] ++
                         (emitStoreR0Abs (Hop3ProdRam.t 17) ++
                          (emitLoadAbs (Hop3ProdRam.t 15) ++ ([insExt5GetLimb 3, insMovFromR0 2] ++
                           (emitLoadAbs (Hop3ProdRam.t 17) ++ ([insAddR 2] ++
                            (emitStoreR0Abs (Hop3ProdRam.t 17) ++
                             ((emitLoadIdx Hop3ProdRam.claimedVals (Hop3ProdRam.t 17) ++ emitStoreAbs (Hop3ProdRam.t 16)) ++
                              [insJmp 10949]))))))))))))))))))))))))) := by
            simpa only [List.append_assoc] using cVar
          obtain ⟨cvLd, rv1⟩ := codeAt_split hVR (n := 3) (emitLoadAbs_len _)
          obtain ⟨cvG1, rv2⟩ := codeAt_split rv1 (n := 1) rfl
          obtain ⟨cvB0, rv3⟩ := codeAt_split (codeAt_reidx 10690 rv2 (by omega)) (n := 4) (emitBeqImm_len _ _)
          obtain ⟨cvB1, rv4⟩ := codeAt_split (codeAt_reidx 10694 rv3 (by omega)) (n := 4) (emitBeqImm_len _ _)
          obtain ⟨cvS2, rv5⟩ := codeAt_split (codeAt_reidx 10698 rv4 (by omega)) (n := 11) (by simp)
          obtain ⟨cvJ2, rv6⟩ := codeAt_split (codeAt_reidx 10709 rv5 (by omega)) (n := 1) rfl
          obtain ⟨cvS0, rv7⟩ := codeAt_split (codeAt_reidx 10710 rv6 (by omega)) (n := 11) (by simp)
          obtain ⟨cvJ0, rv8⟩ := codeAt_split (codeAt_reidx 10721 rv7 (by omega)) (n := 1) rfl
          obtain ⟨cvS1, rv9⟩ := codeAt_split (codeAt_reidx 10722 rv8 (by omega)) (n := 11) (by simp)
          obtain ⟨cvMw, rv10⟩ := codeAt_split (codeAt_reidx 10733 rv9 (by omega)) (n := 6) (emitLoadIdx_len _ _)
          obtain ⟨cvMv2, rv11⟩ := codeAt_split (codeAt_reidx 10739 rv10 (by omega)) (n := 1) rfl
          obtain ⟨cvL15a, rv12⟩ := codeAt_split (codeAt_reidx 10740 rv11 (by omega)) (n := 3) (emitLoadAbs_len _)
          obtain ⟨cvG2M, rv13⟩ := codeAt_split (codeAt_reidx 10743 rv12 (by omega)) (n := 2) rfl
          obtain ⟨cvSt17a, rv14⟩ := codeAt_split (codeAt_reidx 10745 rv13 (by omega)) (n := 5) (emitStoreR0Abs_len _)
          obtain ⟨cvMco, rv15⟩ := codeAt_split (codeAt_reidx 10750 rv14 (by omega)) (n := 6) (emitLoadIdx_len _ _)
          obtain ⟨cvMv2b, rv16⟩ := codeAt_split (codeAt_reidx 10756 rv15 (by omega)) (n := 1) rfl
          obtain ⟨cvL17a, rv17⟩ := codeAt_split (codeAt_reidx 10757 rv16 (by omega)) (n := 3) (emitLoadAbs_len _)
          obtain ⟨cvAdd1, rv18⟩ := codeAt_split (codeAt_reidx 10760 rv17 (by omega)) (n := 1) rfl
          obtain ⟨cvSt17b, rv19⟩ := codeAt_split (codeAt_reidx 10761 rv18 (by omega)) (n := 5) (emitStoreR0Abs_len _)
          obtain ⟨cvL15b, rv20⟩ := codeAt_split (codeAt_reidx 10766 rv19 (by omega)) (n := 3) (emitLoadAbs_len _)
          obtain ⟨cvG3M, rv21⟩ := codeAt_split (codeAt_reidx 10769 rv20 (by omega)) (n := 2) rfl
          obtain ⟨cvL17b, rv22⟩ := codeAt_split (codeAt_reidx 10771 rv21 (by omega)) (n := 3) (emitLoadAbs_len _)
          obtain ⟨cvAdd2, rv23⟩ := codeAt_split (codeAt_reidx 10774 rv22 (by omega)) (n := 1) rfl
          obtain ⟨cvSt17c, rv24⟩ := codeAt_split (codeAt_reidx 10775 rv23 (by omega)) (n := 5) (emitStoreR0Abs_len _)
          obtain ⟨cvCl, cvJmp⟩ := codeAt_split (codeAt_reidx 10780 rv24 (by omega)) (n := 9) (by simp)
          have cvJmp' := codeAt_reidx 10789 cvJmp (by omega)
          obtain ⟨fv0, sv0, hfv0, hsv0, hpv0, hqv0, rvv0⟩ := exec_emitLoadAbs (cok_lt_ord (by decide)) cvLd fd sd hpd trivial rd
          obtain ⟨fv1, sv1, hfv1, hsv1, hpv1, hqv1, rvv1⟩ := exec_ext5GetLimb 1 (by decide) (codeAt_head cvG1) fv0 sv0 hpv0 trivial rvv0
          have hsv1 : sv1.mem = memWrite st.mem (Hop3ProdRam.t 15) cellNd ∧ sv1.r0 = Goldilocks.ofNat (v7SourceCode col.source) := by
            rw [hqv1, hqv0, hmd, hsa8.1, memWrite_same]; exact ⟨rfl, hc1⟩
          -- Determine `(mat, width, clOff, rows)` for `col.source`:
          have hMatSel : ∃ (mat w clOff : Nat) (rows : Array (Array GoldilocksExt5)) (fm : Nat) (sm : VmState),
              fm < fv1 ∧ sv1.step < sm.step ∧ sm.pc = 10733 ∧
              mat < Hop3ProdRam.maxMats ∧ col.index < w ∧ clOff + 2 * w ≤ Hop3ProdRam.maxClaimed ∧
              sm.mem = memWrite sv1.mem (Hop3ProdRam.t 16) (GoldilocksExt5.embed (Goldilocks.ofNat mat)) ∧
              st0.mem (Hop3ProdRam.matW + mat) = GoldilocksExt5.embed (Goldilocks.ofNat w) ∧
              st0.mem (Hop3ProdRam.matClOff + mat) = GoldilocksExt5.embed (Goldilocks.ofNat clOff) ∧
              (∀ r < 2, ∀ cIdx < w, st0.mem (Hop3ProdRam.claimedVals + clOff + r * w + cIdx) = (rows.getD r #[]).getD cIdx 0) ∧
              (rows.getD (if col.next then 1 else 0) #[]).getD col.index 0 = view.var col ∧
              runMicroVmFuel prog pubIo memSize tape fm sm = some true := by
            have hPosSv1 : (sv1.mem (Hop3ProdRam.t 5)).c0.toNat = pos := by
              rw [hsv1.1, memWrite_ne (by decide), hFr _ (hFrameAt _ (by decide)), hPos0]
              exact gl_toNat_ofNat_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxCirc at *; omega))
            obtain ⟨fbr0, sbr0, hfbr0, hsbr0, rbr0, hbr0⟩ := exec_emitBeqImm_split (by decide) cvB0 hpv1 rvv1
            cases hsrc : col.source with
            | preprocessed =>
              rw [hsrc] at hNdWf
              have hHasPrep : prepIdxOpt.isSome = true := by
                rcases hCirc0.prep_spec with ⟨_, hpw0, _, _, _⟩ | ⟨_, _, _, _, _, _, hsome, _, _, _⟩
                · omega
                · rw [hsome]; rfl
              obtain ⟨mat, hmat, hActM, hW, clOff, hClBound, hClOff, hVals⟩ := hOpen0.prep_mat hHasPrep
              rcases hbr0 with ⟨_, hsbr0'⟩ | ⟨hne, _⟩
              · obtain ⟨fa, sa, hfa, hsa, hpa, hma, ra⟩ :=
                  exec_loadIdxStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cvS0 fbr0 sbr0 (by rw [hsbr0'])
                    (by dsimp only; rw [hsbr0', hPosSv1]; exact cok_lt_ord (by unfold Hop3ProdRam.actPrepMat Hop3ProdRam.maxCirc at *; omega)) rbr0
                obtain ⟨fb, sb, hfb, hsb, hpb, hqb, rb⟩ := exec_jmp (by decide) (codeAt_head cvJ0) fa sa hpa trivial ra
                have hActVal : sv1.mem (pos + Hop3ProdRam.actPrepMat) = GoldilocksExt5.embed (Goldilocks.ofNat mat) := by
                  rw [hsv1.1, memWrite_ne (by unfold Hop3ProdRam.actPrepMat Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                      show pos + Hop3ProdRam.actPrepMat = Hop3ProdRam.actPrepMat + pos by omega,
                      hFr _ (by unfold Frame Hop3ProdRam.actPrepMat Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeH Hop3ProdRam.maxCirc at *; omega)]
                  exact hActM
                refine ⟨mat, c.preprocessedWidth, clOff, prepRows, fb, sb, by omega, by omega, hpb,
                  hmat, hNdWf, hClBound, ?_, hW, hClOff, hVals, ?_, rb⟩
                · rw [hqb, hma, hsbr0', hPosSv1, hActVal]; rfl
                · cases hnx : col.next <;> simp [RowValues.var, hsrc, hnx, hView.1, hView.2.1]
              · rw [hsv1.2, hsrc] at hne; exact False.elim (hne rfl)
            | main =>
              rw [hsrc] at hNdWf
              obtain ⟨mat, hmat, hActM, hW, clOff, hClBound, hClOff, hVals⟩ := hOpen0.s1_mat
              rcases hbr0 with ⟨heq, _⟩ | ⟨_, hsbr0'⟩
              · rw [hsv1.2, hsrc] at heq
                exact False.elim ((by decide : Goldilocks.ofNat 1 ≠ Goldilocks.ofNat 0) heq)
              · obtain ⟨fbr1, sbr1, hfbr1, hsbr1, rbr1, hbr1⟩ := exec_emitBeqImm_split (by decide) cvB1 (by rw [hsbr0']) rbr0
                rcases hbr1 with ⟨_, hsbr1'⟩ | ⟨hne, _⟩
                · obtain ⟨fa, sa, hfa, hsa, hpa, hma, ra⟩ :=
                    exec_loadIdxStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cvS1 fbr1 sbr1 (by rw [hsbr1'])
                      (by dsimp only; rw [hsbr1', hsbr0', hPosSv1]; exact cok_lt_ord (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.maxCirc at *; omega)) rbr1
                  have hActVal : sv1.mem (pos + Hop3ProdRam.actS1Mat) = GoldilocksExt5.embed (Goldilocks.ofNat mat) := by
                    rw [hsv1.1, memWrite_ne (by unfold Hop3ProdRam.actS1Mat Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                        show pos + Hop3ProdRam.actS1Mat = Hop3ProdRam.actS1Mat + pos by omega,
                        hFr _ (by unfold Frame Hop3ProdRam.actS1Mat Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeH Hop3ProdRam.maxCirc at *; omega)]
                    exact hActM
                  refine ⟨mat, c.mainWidth, clOff, s1Rows, fa, sa, by omega, by omega, hpa,
                    hmat, hNdWf, hClBound, ?_, hW, hClOff, hVals, ?_, ra⟩
                  · rw [hma, hsbr1', hsbr0', hPosSv1, hActVal]; rfl
                  · cases hnx : col.next <;> simp [RowValues.var, hsrc, hnx, hView.2.2.1, hView.2.2.2.1]
                · rw [hsbr0', hsv1.2, hsrc] at hne; exact False.elim (hne rfl)
            | stage2 =>
              rw [hsrc] at hNdWf
              obtain ⟨mat, hmat, hActM, hW, clOff, hClBound, hClOff, hVals⟩ := hOpen0.s2_mat
              rcases hbr0 with ⟨heq, _⟩ | ⟨_, hsbr0'⟩
              · rw [hsv1.2, hsrc] at heq
                exact False.elim ((by decide : Goldilocks.ofNat 2 ≠ Goldilocks.ofNat 0) heq)
              · obtain ⟨fbr1, sbr1, hfbr1, hsbr1, rbr1, hbr1⟩ := exec_emitBeqImm_split (by decide) cvB1 (by rw [hsbr0']) rbr0
                rcases hbr1 with ⟨heq, _⟩ | ⟨_, hsbr1'⟩
                · rw [hsbr0', hsv1.2, hsrc] at heq
                  exact False.elim ((by decide : Goldilocks.ofNat 2 ≠ Goldilocks.ofNat 1) heq)
                · obtain ⟨fa, sa, hfa, hsa, hpa, hma, ra⟩ :=
                    exec_loadIdxStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cvS2 fbr1 sbr1 (by rw [hsbr1'])
                      (by dsimp only; rw [hsbr1', hsbr0', hPosSv1]; exact cok_lt_ord (by unfold Hop3ProdRam.actS2Mat Hop3ProdRam.maxCirc at *; omega)) rbr1
                  obtain ⟨fb, sb, hfb, hsb, hpb, hqb, rb⟩ := exec_jmp (by decide) (codeAt_head cvJ2) fa sa hpa trivial ra
                  have hActVal : sv1.mem (pos + Hop3ProdRam.actS2Mat) = GoldilocksExt5.embed (Goldilocks.ofNat mat) := by
                    rw [hsv1.1, memWrite_ne (by unfold Hop3ProdRam.actS2Mat Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                        show pos + Hop3ProdRam.actS2Mat = Hop3ProdRam.actS2Mat + pos by omega,
                        hFr _ (by unfold Frame Hop3ProdRam.actS2Mat Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeH Hop3ProdRam.maxCirc at *; omega)]
                    exact hActM
                  refine ⟨mat, c.stage2Width, clOff, s2Rows, fb, sb, by omega, by omega, hpb,
                    hmat, hNdWf, hClBound, ?_, hW, hClOff, hVals, ?_, rb⟩
                  · rw [hqb, hma, hsbr1', hsbr0', hPosSv1, hActVal]; rfl
                  · cases hnx : col.next <;> simp [RowValues.var, hsrc, hnx, hView.2.2.2.2.1, hView.2.2.2.2.2]
          obtain ⟨mat, w, clOff, rows, fm, sm, hfm, hsm, hpm, hmat, hColW, hClBound, hmm, hW0, hClOff0, hVals0, hRowEq, rm⟩ := hMatSel
          have hMatNat : (sm.mem (Hop3ProdRam.t 16)).c0.toNat = mat := by
            rw [hmm, memWrite_same]; exact gl_toNat_ofNat_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxMats at *; omega))
          have hSmFr : ∀ a, a ≠ Hop3ProdRam.t 15 → a ≠ Hop3ProdRam.t 16 → sm.mem a = st.mem a := fun a h15 h16 => by
            rw [hmm, memWrite_ne h16, hsv1.1, memWrite_ne h15]
          have hMatW : sm.mem (mat + Hop3ProdRam.matW) = GoldilocksExt5.embed (Goldilocks.ofNat w) := by
            rw [hSmFr _ (by unfold Hop3ProdRam.matW Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                  (by unfold Hop3ProdRam.matW Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                show mat + Hop3ProdRam.matW = Hop3ProdRam.matW + mat by omega,
                hFr _ (by unfold Frame Hop3ProdRam.matW Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeH Hop3ProdRam.maxMats at *; omega)]
            exact hW0
          have hMatCO : sm.mem (mat + Hop3ProdRam.matClOff) = GoldilocksExt5.embed (Goldilocks.ofNat clOff) := by
            rw [hSmFr _ (by unfold Hop3ProdRam.matClOff Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                  (by unfold Hop3ProdRam.matClOff Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                show mat + Hop3ProdRam.matClOff = Hop3ProdRam.matClOff + mat by omega,
                hFr _ (by unfold Frame Hop3ProdRam.matClOff Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeH Hop3ProdRam.maxMats at *; omega)]
            exact hClOff0
          set nextN : Nat := if col.next then 1 else 0
          have hnextLt : nextN < 2 := by dsimp only [nextN]; cases col.next <;> decide
          -- `p4_cn1_rd = 10733`: compute `clOff + nextN * w + col.index` -> `t[17]` and load `claimedVals`:
          obtain ⟨fc0, sc0, hfc0, hsc0, hpc0, ⟨_, _, hr0c0, hmc0, _, _⟩, rc0⟩ :=
            exec_emitLoadIdx (cok_lt_ord (by decide)) cvMw fm sm hpm
              (by dsimp only; rw [hMatNat]; exact cok_lt_ord (by unfold Hop3ProdRam.matW Hop3ProdRam.maxMats at *; omega)) rm
          obtain ⟨fc1, sc1, hfc1, hsc1, hpc1, hqc1, rc1⟩ := exec_movFromR0 2 (by decide) (codeAt_head cvMv2) fc0 sc0 hpc0 trivial rc0
          obtain ⟨fc2, sc2, hfc2, hsc2, hpc2, hqc2, rc2⟩ := exec_emitLoadAbs (cok_lt_ord (by decide)) cvL15a fc1 sc1 hpc1 trivial rc1
          obtain ⟨fc3, sc3, hfc3, hsc3, hpc3, hqc3, rc3⟩ := exec_ext5GetLimb 2 (by decide) (codeAt_head cvG2M) fc2 sc2 hpc2 trivial rc2
          obtain ⟨fc4, sc4, hfc4, hsc4, hpc4, hqc4, rc4⟩ := exec_mulR 2 (by decide) (codeAt_head (codeAt_tail cvG2M)) fc3 sc3 hpc3 trivial rc3
          obtain ⟨fc5, sc5, hfc5, hsc5, hpc5, hqc5, rc5⟩ := exec_emitStoreR0Abs (cok_lt_ord (by decide)) cvSt17a fc4 sc4 hpc4 trivial rc4
          have hmc5 : sc5.mem = memWrite sm.mem (Hop3ProdRam.t 17) (GoldilocksExt5.embed (Goldilocks.ofNat (nextN * w))) := by
            have h15m : sm.mem (Hop3ProdRam.t 15) = cellNd := by rw [hmm, memWrite_ne (by decide), hsv1.1, memWrite_same]
            rw [hqc5, hqc4, hqc3, hqc2, hqc1]
            simp only [VmState.setReg, VmState.getReg, hmc0, h15m, hr0c0, hMatNat, hMatW,
              GoldilocksExt5.embed, ext5GetLimb, hc2, gl_mul_ofNat_eq]
          obtain ⟨fc6, sc6, hfc6, hsc6, hpc6, ⟨_, _, hr0c6, hmc6, _, _⟩, rc6⟩ :=
            exec_emitLoadIdx (cok_lt_ord (by decide)) cvMco fc5 sc5 hpc5
              (by dsimp only; rw [hmc5, memWrite_ne (by decide), hMatNat]; exact cok_lt_ord (by unfold Hop3ProdRam.matClOff Hop3ProdRam.maxMats at *; omega)) rc5
          obtain ⟨fc7, sc7, hfc7, hsc7, hpc7, hqc7, rc7⟩ := exec_movFromR0 2 (by decide) (codeAt_head cvMv2b) fc6 sc6 hpc6 trivial rc6
          obtain ⟨fc8, sc8, hfc8, hsc8, hpc8, hqc8, rc8⟩ := exec_emitLoadAbs (cok_lt_ord (by decide)) cvL17a fc7 sc7 hpc7 trivial rc7
          obtain ⟨fc9, sc9, hfc9, hsc9, hpc9, hqc9, rc9⟩ := exec_addR 2 (by decide) (codeAt_head cvAdd1) fc8 sc8 hpc8 trivial rc8
          obtain ⟨fc10, sc10, hfc10, hsc10, hpc10, hqc10, rc10⟩ := exec_emitStoreR0Abs (cok_lt_ord (by decide)) cvSt17b fc9 sc9 hpc9 trivial rc9
          have hmc10 : sc10.mem = memWrite sm.mem (Hop3ProdRam.t 17) (GoldilocksExt5.embed (Goldilocks.ofNat (nextN * w + clOff))) := by
            have hCO5 : sc5.mem (mat + Hop3ProdRam.matClOff) = GoldilocksExt5.embed (Goldilocks.ofNat clOff) := by
              rw [hmc5, memWrite_ne (by unfold Hop3ProdRam.matClOff Hop3ProdRam.t Hop3ProdRam.tBase; omega), hMatCO]
            have hMat5 : (sc5.mem (Hop3ProdRam.t 16)).c0.toNat = mat := by rw [hmc5, memWrite_ne (by decide), hMatNat]
            have hR2_7 : sc7.r2 = Goldilocks.ofNat clOff := by
              rw [hqc7]; dsimp only [VmState.setReg]; rw [hr0c6, hMat5, hCO5]; rfl
            have hm7 : sc7.mem = sc5.mem := by
              rw [hqc7]; dsimp only [VmState.setReg]; rw [hmc6]; rfl
            have hEq : memWrite (memWrite sm.mem (Hop3ProdRam.t 17) (GoldilocksExt5.embed (Goldilocks.ofNat (nextN * w))))
                (Hop3ProdRam.t 17) (GoldilocksExt5.embed (Goldilocks.ofNat (nextN * w + clOff))) =
                memWrite sm.mem (Hop3ProdRam.t 17) (GoldilocksExt5.embed (Goldilocks.ofNat (nextN * w + clOff))) := by
              funext a; by_cases h : a = Hop3ProdRam.t 17 <;> simp [memWrite, h]
            rw [hqc10, hqc9, hqc8]
            simp only [VmState.getReg, hR2_7, hm7, hmc5, memWrite_same, GoldilocksExt5.embed, gl_add_ofNat_eq]
            exact hEq
          obtain ⟨fc11, sc11, hfc11, hsc11, hpc11, hqc11, rc11⟩ := exec_emitLoadAbs (cok_lt_ord (by decide)) cvL15b fc10 sc10 hpc10 trivial rc10
          obtain ⟨fc12, sc12, hfc12, hsc12, hpc12, hqc12, rc12⟩ := exec_ext5GetLimb 3 (by decide) (codeAt_head cvG3M) fc11 sc11 hpc11 trivial rc11
          obtain ⟨fc13, sc13, hfc13, hsc13, hpc13, hqc13, rc13⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail cvG3M)) fc12 sc12 hpc12 trivial rc12
          obtain ⟨fc14, sc14, hfc14, hsc14, hpc14, hqc14, rc14⟩ := exec_emitLoadAbs (cok_lt_ord (by decide)) cvL17b fc13 sc13 hpc13 trivial rc13
          obtain ⟨fc15, sc15, hfc15, hsc15, hpc15, hqc15, rc15⟩ := exec_addR 2 (by decide) (codeAt_head cvAdd2) fc14 sc14 hpc14 trivial rc14
          obtain ⟨fc16, sc16, hfc16, hsc16, hpc16, hqc16, rc16⟩ := exec_emitStoreR0Abs (cok_lt_ord (by decide)) cvSt17c fc15 sc15 hpc15 trivial rc15
          set clAddr := clOff + nextN * w + col.index
          have hClAddrLt : clAddr < Hop3ProdRam.maxClaimed := by
            have : nextN * w + col.index < 2 * w := by
              cases hnx : col.next
              · simp [nextN, hnx]; omega
              · simp [nextN, hnx]; omega
            omega
          have hmc16 : sc16.mem = memWrite sm.mem (Hop3ProdRam.t 17) (GoldilocksExt5.embed (Goldilocks.ofNat clAddr)) := by
            have h15_10 : sc10.mem (Hop3ProdRam.t 15) = cellNd := by
              rw [hmc10, memWrite_ne (by decide), hmm, memWrite_ne (by decide), hsv1.1, memWrite_same]
            have hEq : memWrite (memWrite sm.mem (Hop3ProdRam.t 17) (GoldilocksExt5.embed (Goldilocks.ofNat (nextN * w + clOff))))
                (Hop3ProdRam.t 17) (GoldilocksExt5.embed (Goldilocks.ofNat clAddr)) =
                memWrite sm.mem (Hop3ProdRam.t 17) (GoldilocksExt5.embed (Goldilocks.ofNat clAddr)) := by
              funext a; by_cases h : a = Hop3ProdRam.t 17 <;> simp [memWrite, h]
            rw [hqc16, hqc15, hqc14, hqc13, hqc12, hqc11]
            simp only [VmState.setReg, VmState.getReg, h15_10, hmc10, memWrite_same,
              GoldilocksExt5.embed, ext5GetLimb, hc3, gl_add_ofNat_eq]
            rw [show nextN * w + clOff + col.index = clAddr by omega]
            exact hEq
          have hClNat : (sc16.mem (Hop3ProdRam.t 17)).c0.toNat = clAddr := by
            rw [hmc16, memWrite_same]; exact gl_toNat_ofNat_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxClaimed at *; omega))
          obtain ⟨fc17, sc17, hfc17, hsc17, hpc17, hmc17, rc17⟩ :=
            exec_loadIdxStoreAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cvCl fc16 sc16 hpc16
              (by dsimp only; rw [hClNat]; exact cok_lt_ord (by unfold Hop3ProdRam.claimedVals Hop3ProdRam.maxClaimed at *; omega)) rc16
          obtain ⟨fc18, sc18, hfc18, hsc18, hpc18, hqc18, rc18⟩ := exec_jmp (by decide) (codeAt_head cvJmp') fc17 sc17 hpc17 trivial rc17
          have hClaimedVal : sc16.mem (clAddr + Hop3ProdRam.claimedVals) = view.var col := by
            rw [hmc16, memWrite_ne (by unfold Hop3ProdRam.claimedVals Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hSmFr _ (by unfold Hop3ProdRam.claimedVals Hop3ProdRam.t Hop3ProdRam.tBase; omega)
                  (by unfold Hop3ProdRam.claimedVals Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                show clAddr + Hop3ProdRam.claimedVals = Hop3ProdRam.claimedVals + clOff + nextN * w + col.index by omega,
                hFr _ (by unfold Frame Hop3ProdRam.claimedVals Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeH Hop3ProdRam.maxClaimed at *; omega),
                hVals0 nextN hnextLt col.index hColW, hRowEq]
          refine ⟨fc18, sc18, by omega, by omega, hpc18, ?_, ?_, rc18⟩
          · rw [hqc18]; dsimp only; rw [hmc17, memWrite_same, hClNat, hClaimedVal]; simp [evalVal, hndEq, evalNode]
          · intro x hx
            rw [hqc18]; dsimp only
            rw [hmc17, memWrite_ne (by unfold Hop3ProdRam.t at *; omega),
                hmc16, memWrite_ne (by unfold Hop3ProdRam.t at *; omega),
                hSmFr x (by unfold Hop3ProdRam.t at *; omega) (by unfold Hop3ProdRam.t at *; omega)]
        | pub idx =>
          rw [hndEq] at hNdCell
          obtain ⟨_, _, hc0, hc1, hIdx20⟩ := hNdCell
          obtain ⟨fd, sd, hfd, hsd, hpd, hmd, rd⟩ :=
            exec_nd_tag_dispatch (tag := 2) (by decide) cDisp fa8 sa8 hpa8 (by dsimp only; rw [hsa8.2, hc0]) ra8
          have hPR : CodeAt prog 10790 ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 16)) ++
              ((emitLoadIdx Hop3ProdRam.publics (Hop3ProdRam.t 16) ++ emitStoreAbs (Hop3ProdRam.t 16)) ++ [insJmp 10949])) := by
            simpa only [List.append_assoc] using cPub
          obtain ⟨cp0, rp1⟩ := codeAt_split hPR (n := 9) (by simp)
          obtain ⟨cp1, cp2⟩ := codeAt_split rp1 (n := 9) (by simp)
          obtain ⟨fb1, sb1, hfb1, hsb1, hpb1, hmb1, rb1⟩ :=
            exec_unpackLimbTo (cok_lt_ord (by decide)) (by decide) (cok_lt_ord (by decide)) cp0 fd sd hpd trivial rd
          have hIdxNat : (sb1.mem (Hop3ProdRam.t 16)).c0.toNat = idx := by
            rw [hmb1, memWrite_same, hmd, hsa8.1, memWrite_same]; dsimp only [GoldilocksExt5.embed, ext5GetLimb]; rw [hc1]
            exact gl_toNat_ofNat_of_lt (cok_lt_ord (by omega))
          obtain ⟨fb2, sb2, hfb2, hsb2, hpb2, hmb2, rb2⟩ :=
            exec_loadIdxStoreAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cp1 fb1 sb1 hpb1
              (by dsimp only; rw [hIdxNat]; exact cok_lt_ord (by unfold Hop3ProdRam.publics; omega)) rb1
          obtain ⟨fb3, sb3, hfb3, hsb3, hpb3, hqb3, rb3⟩ := exec_jmp (by decide) (codeAt_head cp2) fb2 sb2 (by omega) trivial rb2
          have hPubVal : sb1.mem (idx + Hop3ProdRam.publics) = view.publics.getD idx 0 := by
            rw [hmb1, memWrite_ne (by unfold Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                show idx + Hop3ProdRam.publics = Hop3ProdRam.publics + idx by omega,
                hFr _ (by unfold Frame Hop3ProdRam.publics Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeH; omega)]
            exact hPubs0 idx hIdx20
          refine ⟨fb3, sb3, by omega, by omega, hpb3, ?_, ?_, rb3⟩
          · rw [hqb3]; dsimp only; rw [hmb2, memWrite_same, hIdxNat, hPubVal]; simp [evalVal, hndEq, evalNode]
          · intro x hx
            rw [hqb3]; dsimp only
            rw [hmb2, memWrite_ne (by unfold Hop3ProdRam.t at *; omega),
                hmb1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega), hmd, hsa8.1,
                memWrite_ne (by unfold Hop3ProdRam.t at *; omega)]
        | isFirstRow =>
          rw [hndEq] at hNdCell
          obtain ⟨_, _, hc0⟩ := hNdCell
          obtain ⟨fd, sd, hfd, hsd, hpd, hmd, rd⟩ :=
            exec_nd_tag_dispatch (tag := 3) (by decide) cDisp fa8 sa8 hpa8 (by dsimp only; rw [hsa8.2, hc0]) ra8
          have hSR : CodeAt prog 10809 ((emitLoadAbs (Hop3ProdRam.t 9) ++ emitStoreAbs (Hop3ProdRam.t 16)) ++ [insJmp 10949]) := by
            simpa only [List.append_assoc] using cSel3
          obtain ⟨cs0, cs1⟩ := codeAt_split hSR (n := 6) (by simp)
          obtain ⟨fb1, sb1, hfb1, hsb1, hpb1, ⟨hmb1, _⟩, rb1⟩ := exec_copyAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cs0 fd sd hpd trivial rd
          obtain ⟨fb2, sb2, hfb2, hsb2, hpb2, hqb2, rb2⟩ := exec_jmp (by decide) (codeAt_head cs1) fb1 sb1 hpb1 trivial rb1
          refine ⟨fb2, sb2, by omega, by omega, hpb2, ?_, ?_, rb2⟩
          · rw [hqb2]; dsimp only; rw [hmb1, memWrite_same, hmd, hsa8.1, memWrite_ne (by decide), hFr _ (hFrameAt _ (by decide)), hFst0]; simp [evalVal, hndEq, evalNode]
          · intro x hx; rw [hqb2]; dsimp only; rw [hmb1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega), hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega)]
        | isLastRow =>
          rw [hndEq] at hNdCell
          obtain ⟨_, _, hc0⟩ := hNdCell
          obtain ⟨fd, sd, hfd, hsd, hpd, hmd, rd⟩ :=
            exec_nd_tag_dispatch (tag := 4) (by decide) cDisp fa8 sa8 hpa8 (by dsimp only; rw [hsa8.2, hc0]) ra8
          have hSR : CodeAt prog 10816 ((emitLoadAbs (Hop3ProdRam.t 10) ++ emitStoreAbs (Hop3ProdRam.t 16)) ++ [insJmp 10949]) := by
            simpa only [List.append_assoc] using cSel4
          obtain ⟨cs0, cs1⟩ := codeAt_split hSR (n := 6) (by simp)
          obtain ⟨fb1, sb1, hfb1, hsb1, hpb1, ⟨hmb1, _⟩, rb1⟩ := exec_copyAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cs0 fd sd hpd trivial rd
          obtain ⟨fb2, sb2, hfb2, hsb2, hpb2, hqb2, rb2⟩ := exec_jmp (by decide) (codeAt_head cs1) fb1 sb1 hpb1 trivial rb1
          refine ⟨fb2, sb2, by omega, by omega, hpb2, ?_, ?_, rb2⟩
          · rw [hqb2]; dsimp only; rw [hmb1, memWrite_same, hmd, hsa8.1, memWrite_ne (by decide), hFr _ (hFrameAt _ (by decide)), hLst0]; simp [evalVal, hndEq, evalNode]
          · intro x hx; rw [hqb2]; dsimp only; rw [hmb1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega), hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega)]
        | isTransition =>
          rw [hndEq] at hNdCell
          obtain ⟨_, _, hc0⟩ := hNdCell
          obtain ⟨fd, sd, hfd, hsd, hpd, hmd, rd⟩ :=
            exec_nd_tag_dispatch (tag := 5) (by decide) cDisp fa8 sa8 hpa8 (by dsimp only; rw [hsa8.2, hc0]) ra8
          have hSR : CodeAt prog 10823 ((emitLoadAbs (Hop3ProdRam.t 11) ++ emitStoreAbs (Hop3ProdRam.t 16)) ++ [insJmp 10949]) := by
            simpa only [List.append_assoc] using cSel5
          obtain ⟨cs0, cs1⟩ := codeAt_split hSR (n := 6) (by simp)
          obtain ⟨fb1, sb1, hfb1, hsb1, hpb1, ⟨hmb1, _⟩, rb1⟩ := exec_copyAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cs0 fd sd hpd trivial rd
          obtain ⟨fb2, sb2, hfb2, hsb2, hpb2, hqb2, rb2⟩ := exec_jmp (by decide) (codeAt_head cs1) fb1 sb1 hpb1 trivial rb1
          refine ⟨fb2, sb2, by omega, by omega, hpb2, ?_, ?_, rb2⟩
          · rw [hqb2]; dsimp only; rw [hmb1, memWrite_same, hmd, hsa8.1, memWrite_ne (by decide), hFr _ (hFrameAt _ (by decide)), hTr0]; simp [evalVal, hndEq, evalNode]
          · intro x hx; rw [hqb2]; dsimp only; rw [hmb1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega), hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega)]
        | add a b =>
          rw [hndEq] at hNdCell hNdWf
          dsimp only [CokNodeWf] at hNdWf
          obtain ⟨_, _, hc0, hc1, hc2, haM, hbM⟩ := hNdCell
          obtain ⟨fd, sd, hfd, hsd, hpd, hmd, rd⟩ :=
            exec_nd_tag_dispatch (tag := 6) (by decide) cDisp fa8 sa8 hpa8 (by dsimp only; rw [hsa8.2, hc0]) ra8
          obtain ⟨cb0, cb1⟩ := codeAt_split cAdd (n := 39) (by simp)
          obtain ⟨fb1, sb1, hfb1, hsb1, hpb1, ⟨hRes, hBFr⟩, rb1⟩ :=
            exec_nd_binop (op := 0) (va := (sweepPrefix c.graph.nodes view i).getD a 0)
              (vb := (sweepPrefix c.graph.nodes view i).getD b 0) haM hbM cb0 fd sd hpd
              ⟨by rw [hmd, hsa8.1, memWrite_same]; exact hc1,
               by rw [hmd, hsa8.1, memWrite_same]; exact hc2,
               by rw [hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact hPref a hNdWf.1,
               by rw [hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact hPref b hNdWf.2⟩ rd
          obtain ⟨fb2, sb2, hfb2, hsb2, hpb2, hqb2, rb2⟩ := exec_jmp (by decide) (codeAt_head cb1) fb1 sb1 hpb1 trivial rb1
          refine ⟨fb2, sb2, by omega, by omega, hpb2, ?_, ?_, rb2⟩
          · rw [hqb2]; dsimp only; rw [hRes]
            dsimp only [evalVal]; rw [hndEq]; rfl
          · intro x hx; rw [hqb2]; dsimp only; rw [hBFr x ⟨by unfold Hop3ProdRam.t at *; omega, by unfold Hop3ProdRam.t at *; omega, by unfold Hop3ProdRam.t at *; omega⟩, hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega)]
        | sub a b =>
          rw [hndEq] at hNdCell hNdWf
          dsimp only [CokNodeWf] at hNdWf
          obtain ⟨_, _, hc0, hc1, hc2, haM, hbM⟩ := hNdCell
          obtain ⟨fd, sd, hfd, hsd, hpd, hmd, rd⟩ :=
            exec_nd_tag_dispatch (tag := 7) (by decide) cDisp fa8 sa8 hpa8 (by dsimp only; rw [hsa8.2, hc0]) ra8
          obtain ⟨cb0, cb1⟩ := codeAt_split cSub (n := 39) (by simp)
          obtain ⟨fb1, sb1, hfb1, hsb1, hpb1, ⟨hRes, hBFr⟩, rb1⟩ :=
            exec_nd_binop (op := 1) (va := (sweepPrefix c.graph.nodes view i).getD a 0)
              (vb := (sweepPrefix c.graph.nodes view i).getD b 0) haM hbM cb0 fd sd hpd
              ⟨by rw [hmd, hsa8.1, memWrite_same]; exact hc1,
               by rw [hmd, hsa8.1, memWrite_same]; exact hc2,
               by rw [hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact hPref a hNdWf.1,
               by rw [hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact hPref b hNdWf.2⟩ rd
          obtain ⟨fb2, sb2, hfb2, hsb2, hpb2, hqb2, rb2⟩ := exec_jmp (by decide) (codeAt_head cb1) fb1 sb1 hpb1 trivial rb1
          refine ⟨fb2, sb2, by omega, by omega, hpb2, ?_, ?_, rb2⟩
          · rw [hqb2]; dsimp only; rw [hRes]
            dsimp only [evalVal]; rw [hndEq]; rfl
          · intro x hx; rw [hqb2]; dsimp only; rw [hBFr x ⟨by unfold Hop3ProdRam.t at *; omega, by unfold Hop3ProdRam.t at *; omega, by unfold Hop3ProdRam.t at *; omega⟩, hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega)]
        | mul a b =>
          rw [hndEq] at hNdCell hNdWf
          dsimp only [CokNodeWf] at hNdWf
          obtain ⟨_, _, hc0, hc1, hc2, haM, hbM⟩ := hNdCell
          obtain ⟨fd, sd, hfd, hsd, hpd, hmd, rd⟩ :=
            exec_nd_tag_dispatch (tag := 8) (by decide) cDisp fa8 sa8 hpa8 (by dsimp only; rw [hsa8.2, hc0]) ra8
          obtain ⟨fb1, sb1, hfb1, hsb1, hpb1, ⟨hRes, hBFr⟩, rb1⟩ :=
            exec_nd_binop (op := 2) (va := (sweepPrefix c.graph.nodes view i).getD a 0)
              (vb := (sweepPrefix c.graph.nodes view i).getD b 0) haM hbM cMul fd sd hpd
              ⟨by rw [hmd, hsa8.1, memWrite_same]; exact hc1,
               by rw [hmd, hsa8.1, memWrite_same]; exact hc2,
               by rw [hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact hPref a hNdWf.1,
               by rw [hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega)]; exact hPref b hNdWf.2⟩ rd
          refine ⟨fb1, sb1, by omega, by omega, hpb1, ?_, ?_, rb1⟩
          · rw [hRes]
            dsimp only [evalVal]; rw [hndEq]; rfl
          · intro x hx; rw [hBFr x ⟨by unfold Hop3ProdRam.t at *; omega, by unfold Hop3ProdRam.t at *; omega, by unfold Hop3ProdRam.t at *; omega⟩, hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega)]
        | neg a =>
          rw [hndEq] at hNdCell hNdWf
          dsimp only [CokNodeWf] at hNdWf
          obtain ⟨_, _, hc0, hc1, haM⟩ := hNdCell
          obtain ⟨fd, sd, hfd, hsd, hpd, hmd, rd⟩ :=
            exec_nd_tag_dispatch (tag := 9) (by decide) cDisp fa8 sa8 hpa8 (by dsimp only; rw [hsa8.2, hc0]) ra8
          have hNR : CodeAt prog 10638 ((emitLoadAbs (Hop3ProdRam.t 15) ++ [insExt5GetLimb 1] ++ emitStoreR0Abs (Hop3ProdRam.t 16)) ++
              ((emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 16) ++ emitStoreAbs (Hop3ProdRam.t 17)) ++
               (emitLoadAbs Ram.CONST_ZERO ++ (emitExt5SubAbs (Hop3ProdRam.t 17) ++
                (emitStoreAbs (Hop3ProdRam.t 16) ++ [insJmp 10949]))))) := by
            simpa only [List.append_assoc] using cNeg
          obtain ⟨cn0, rn1⟩ := codeAt_split hNR (n := 9) (by simp)
          obtain ⟨cn1, rn2⟩ := codeAt_split rn1 (n := 9) (by simp)
          obtain ⟨cn2, rn3⟩ := codeAt_split (codeAt_reidx 10656 rn2 (by omega)) (n := 3) (emitLoadAbs_len _)
          obtain ⟨cn3, rn4⟩ := codeAt_split (codeAt_reidx 10659 rn3 (by omega)) (n := 3) (emitExt5SubAbs_len _)
          obtain ⟨cn4, cn5⟩ := codeAt_split (codeAt_reidx 10662 rn4 (by omega)) (n := 3) (emitStoreAbs_len _)
          obtain ⟨fb1, sb1, hfb1, hsb1, hpb1, hmb1, rb1⟩ :=
            exec_unpackLimbTo (cok_lt_ord (by decide)) (by decide) (cok_lt_ord (by decide)) cn0 fd sd hpd trivial rd
          have haNat : (sb1.mem (Hop3ProdRam.t 16)).c0.toNat = a := by
            rw [hmb1, memWrite_same, hmd, hsa8.1, memWrite_same]; dsimp only [GoldilocksExt5.embed, ext5GetLimb]; rw [hc1]
            exact gl_toNat_ofNat_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxNodes at *; omega))
          obtain ⟨fb2, sb2, hfb2, hsb2, hpb2, hmb2, rb2⟩ :=
            exec_loadIdxStoreAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cn1 fb1 sb1 hpb1
              (by dsimp only; rw [haNat]; exact cok_lt_ord (by unfold Hop3ProdRam.nodeH Hop3ProdRam.maxNodes at *; omega)) rb1
          obtain ⟨fb3, sb3, hfb3, hsb3, hpb3, hqb3, rb3⟩ := exec_emitLoadAbs (cok_lt_ord (by decide)) cn2 fb2 sb2 (by omega) trivial rb2
          obtain ⟨fb4, sb4, hfb4, hsb4, hpb4, hqb4, rb4⟩ := exec_emitExt5SubAbs (cok_lt_ord (by decide)) cn3 fb3 sb3 hpb3 trivial rb3
          obtain ⟨fb5, sb5, hfb5, hsb5, hpb5, hqb5, rb5⟩ := exec_emitStoreAbs (cok_lt_ord (by decide)) cn4 fb4 sb4 hpb4 trivial rb4
          obtain ⟨fb6, sb6, hfb6, hsb6, hpb6, hqb6, rb6⟩ := exec_jmp (by decide) (codeAt_head cn5) fb5 sb5 hpb5 trivial rb5
          have hValA : sb1.mem (a + Hop3ProdRam.nodeH) = (sweepPrefix c.graph.nodes view i).getD a 0 := by
            rw [hmb1, memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                hmd, hsa8.1, memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                show a + Hop3ProdRam.nodeH = Hop3ProdRam.nodeH + a by omega]
            exact hPref a hNdWf
          have hZero2 : sb2.mem Ram.CONST_ZERO = GoldilocksExt5.zero := by
            rw [hmb2, memWrite_ne (by decide), hmb1, memWrite_ne (by decide), hmd, hsa8.1,
                memWrite_ne (by decide), hFr _ (hFrameAt _ (by decide)), hZero0]
          refine ⟨fb6, sb6, by omega, by omega, hpb6, ?_, ?_, rb6⟩
          · rw [hqb6, hqb5]; dsimp only; rw [memWrite_same, hqb4, hqb3]; dsimp only
            rw [hZero2, hmb2, memWrite_same, haNat, hValA, cok_ext5_zero_sub_eq_neg]
            simp [evalVal, hndEq, evalNode]; rfl
          · intro x hx
            rw [hqb6, hqb5]; dsimp only
            rw [memWrite_ne (by unfold Hop3ProdRam.t at *; omega), hqb4, hqb3]; dsimp only
            rw [hmb2, memWrite_ne (by unfold Hop3ProdRam.t at *; omega),
                hmb1, memWrite_ne (by unfold Hop3ProdRam.t at *; omega), hmd, hsa8.1,
                memWrite_ne (by unfold Hop3ProdRam.t at *; omega)]
      obtain ⟨fb, sb, hfb, hsb, hpb, hVal16, hArmFr, rb⟩ := hArm
      -- `p4_cn_store = 10949`: store `t[16]` -> `nodeH[i]`, increment `t[14]`, jump to `10579`:
      obtain ⟨cStNd, cIncJ⟩ := codeAt_split cStore' (n := 11) (emitStoreIdxFrom_len _ _ _)
      have hiNatSb : (sb.mem (Hop3ProdRam.t 14)).c0.toNat = i := by
        rw [hArmFr _ (by decide), hTi]
        exact gl_toNat_ofNat_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxNodes at *; omega))
      obtain ⟨fs1, ss1, hfs1, hss1, hps1, ⟨_, hms1, _⟩, rs1⟩ :=
        exec_emitStoreIdxFrom (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cStNd fb sb hpb
          (by dsimp only; rw [hiNatSb]; exact cok_lt_ord (by unfold Hop3ProdRam.nodeH Hop3ProdRam.maxNodes at *; omega)) rb
      obtain ⟨fs2, ss2, hfs2, hss2, hps2, hms2, rs2⟩ :=
        exec_incAddrJmp (cok_lt_ord (by decide)) (by decide) cIncJ fs1 ss1 hps1 trivial rs1
      have hms2' : ss2.mem = memWrite (memWrite sb.mem (Hop3ProdRam.nodeH + i) evalVal)
          (Hop3ProdRam.t 14) (GoldilocksExt5.embed (Goldilocks.ofNat (i + 1))) := by
        rw [hms2, hms1, hiNatSb, show i + Hop3ProdRam.nodeH = Hop3ProdRam.nodeH + i by omega, hVal16,
            memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega),
            hArmFr _ (by decide), hTi]
        simp only [GoldilocksExt5.embed, gl_add_ofNat_eq]
      have hInvNext : Inv (i + 1) ss2 := by
        refine ⟨by omega, by rw [hms2', memWrite_same], ?_, ?_⟩
        · intro j hj
          rw [hms2', memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
          by_cases hji : j = i
          · have hgd : c.graph.nodes.getD i (.const Goldilocks.zero) = nd := by
              simp [Array.getD, show i < c.graph.nodes.size from hiLt, nd]
            rw [hji, memWrite_same, sweepPrefix_getD_last, hgd]
          · rw [memWrite_ne (by omega), hArmFr _ (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega),
                sweepPrefix_getD_lt c.graph.nodes view (by omega)]
            exact hPref j (by omega)
        · intro a ha
          rw [hms2', memWrite_ne (by intro h; exact ha.1 (by rw [h]; unfold Hop3ProdRam.t; omega)),
              memWrite_ne (by intro h; exact ha.2 (by rw [h]; omega)),
              hArmFr a (by intro ⟨h1, h2⟩; exact ha.1 ⟨by unfold Hop3ProdRam.t at *; omega, by unfold Hop3ProdRam.t at *; omega⟩),
              hFr a ha]
      obtain ⟨fEnd, stEnd, hfEnd, hsEnd, hpEnd, hPostEnd, rEnd⟩ :=
        ih (i + 1) (by omega) fs2 ss2 hps2 hInvNext rs2
      exact ⟨fEnd, stEnd, by omega, by omega, hpEnd, hPostEnd, rEnd⟩
  have hInv0 : Inv 0 st0 := ⟨Nat.zero_le _, hI0, fun j hj => by omega, memAgreeOn_refl⟩
  obtain ⟨fEnd, stEnd, hfEnd, hsEnd, hpEnd, ⟨hVals, hFrEnd⟩, rEnd⟩ :=
    hLoop nLen 0 (Nat.zero_add nLen) fuel st0 hpc hInv0 hrun0
  refine ⟨fEnd, stEnd, hfEnd, hsEnd, hpEnd, ⟨?_, hFrEnd⟩, rEnd⟩
  intro i hi
  rw [graph_sweep_eq_sweepPrefix]
  exact hVals i hi

/-- **Certified Zeros Horner Fold (`10970 → 11066`, `96` instrs):**
Computes `t[9] = (c.graph.constraintValues buf).foldl (fun f v => f * alpha + v) 0` from
`NODE_H[0 .. c.graph.nodes.size)` and `ZEROS[zero_off .. +zero_len)`, preserving all memory
outside `{t[9], t[12..17)}`. -/
theorem exec_p4CokZeros {fri : FriParams} {ci lkpPref userMax : Nat}
    {c : Circuit Goldilocks} {prepIdxOpt : Option Nat}
    {buf : Array GoldilocksExt5} {alpha : GoldilocksExt5}
    (hci : ci < Hop3ProdRam.maxCirc)
    (hcode : CodeAt prog 10970 emitP4CokZeros) :
    ExecLeadsP prog pubIo memSize tape 10970 11066
      (fun st =>
        Hop3CircuitRamInv st.mem fri ci c prepIdxOpt lkpPref userMax ∧
        st.mem (Hop3ProdRam.t 6) = GoldilocksExt5.embed (Goldilocks.ofNat ci) ∧
        st.mem Hop3ProdRam.alpha = alpha ∧
        (∀ i < c.graph.nodes.size, st.mem (Hop3ProdRam.nodeH + i) = buf.getD i 0))
      (fun st0 st1 =>
        st1.mem (Hop3ProdRam.t 9) =
          (c.graph.constraintValues buf).foldl (fun acc v => acc * alpha + v) 0 ∧
        MemAgreeOn (fun a => a ≠ Hop3ProdRam.t 9 ∧ ¬ (Hop3ProdRam.t 12 ≤ a ∧ a < Hop3ProdRam.t 17)) st0.mem st1.mem) := by
  have hcodeR : CodeAt prog 10970 (
      ([insMoviNat 0, insExt5FromR0] ++ emitStoreAbs (Hop3ProdRam.t 9)) ++
      ((emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 6) CmOff.ZERO_OFF ++ emitStoreR0Abs (Hop3ProdRam.t 12)) ++
       ((emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 6) CmOff.ZERO_LEN ++ emitStoreR0Abs (Hop3ProdRam.t 13)) ++
        (([insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 14)) ++
         ((emitLoadAbs (Hop3ProdRam.t 13) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 14) ++ [insBeq 2 11066]) ++
          ((emitLoadAbs (Hop3ProdRam.t 12) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 14) ++
            [insAddR 2] ++ emitStoreR0Abs (Hop3ProdRam.t 15)) ++
           ((emitLoadIdx Hop3ProdRam.zeros (Hop3ProdRam.t 15) ++ emitStoreR0Abs (Hop3ProdRam.t 15)) ++
            ((emitLoadIdx Hop3ProdRam.nodeH (Hop3ProdRam.t 15) ++ emitStoreAbs (Hop3ProdRam.t 16)) ++
             ((emitLoadAbs (Hop3ProdRam.t 9) ++ emitExt5MulAbs Hop3ProdRam.alpha ++
               emitExt5AddAbs (Hop3ProdRam.t 16) ++ emitStoreAbs (Hop3ProdRam.t 9)) ++
              (emitLoadAbs (Hop3ProdRam.t 14) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 14) ++ [insJmp 11003])))))))))) := by
    convert hcode using 1; simp only [emitP4CokZeros, List.append_assoc]
  obtain ⟨cZ0, r1⟩ := codeAt_split hcodeR (n := 5) (by simp)
  obtain ⟨cZOff, r2⟩ := codeAt_split r1 (n := 11) (by simp)
  obtain ⟨cZLen, r3⟩ := codeAt_split (codeAt_reidx 10986 r2 (by omega)) (n := 11) (by simp)
  obtain ⟨cZi0, r4⟩ := codeAt_split (codeAt_reidx 10997 r3 (by omega)) (n := 6) (by simp)
  obtain ⟨cGuard, r5⟩ := codeAt_split (codeAt_reidx 11003 r4 (by omega)) (n := 8) (by simp)
  obtain ⟨cAdd, r6⟩ := codeAt_split (codeAt_reidx 11011 r5 (by omega)) (n := 13) (by simp)
  obtain ⟨cLdZ, r7⟩ := codeAt_split (codeAt_reidx 11024 r6 (by omega)) (n := 11) (by simp)
  obtain ⟨cLdN, r8⟩ := codeAt_split (codeAt_reidx 11035 r7 (by omega)) (n := 9) (by simp)
  obtain ⟨cHorn, cInc⟩ := codeAt_split (codeAt_reidx 11044 r8 (by omega)) (n := 12) (by simp)
  have cInc' := codeAt_reidx 11056 cInc (by omega)
  clear hcode hcodeR r1 r2 r3 r4 r5 r6 r7 r8
  intro fuel st0 hpc ⟨hCirc0, hCi0, hAlpha0, hNodes0⟩ hrun0
  set zOff := circZeroOff st0.mem ci
  set zLen := c.graph.zeros.size
  have hZBound : zOff + zLen ≤ Hop3ProdRam.maxZeros := hCirc0.zeroOff_bound
  let Frame : Nat → Prop := fun a => a ≠ Hop3ProdRam.t 9 ∧ ¬ (Hop3ProdRam.t 12 ≤ a ∧ a < Hop3ProdRam.t 17)
  -- Init (`10970..11003`):
  obtain ⟨f1, st1, hf1, hs1, hp1, hm1, r1⟩ := exec_moviExt5StoreAbs (cok_lt_ord (by decide)) cZ0 fuel st0 hpc trivial hrun0
  have hCiNat1 : (st1.mem (Hop3ProdRam.t 6)).c0.toNat = ci := by
    rw [hm1, memWrite_ne (by decide), hCi0]; exact gl_toNat_ofNat_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxCirc at *; omega))
  obtain ⟨f2, st2, hf2, hs2, hp2, hm2, r2⟩ :=
    exec_loadCmStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cZOff f1 st1 hp1
      (by dsimp only; rw [hCiNat1]; exact cok_lt_ord (by unfold Hop3ProdRam.circMeta CmOff.ZERO_OFF Hop3ProdRam.maxCirc at *; omega)) r1
  have hm2' : st2.mem = memWrite st1.mem (Hop3ProdRam.t 12) (GoldilocksExt5.embed (Goldilocks.ofNat zOff)) := by
    rw [hm2, hCiNat1, show 16 * ci + (Hop3ProdRam.circMeta + CmOff.ZERO_OFF) = Hop3ProdRam.circMeta + 16 * ci + CmOff.ZERO_OFF by omega,
        hm1, memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.ZERO_OFF Hop3ProdRam.t Hop3ProdRam.tBase; omega), hCirc0.cm_zeroOff]; rfl
  have hCiNat2 : (st2.mem (Hop3ProdRam.t 6)).c0.toNat = ci := by rw [hm2', memWrite_ne (by decide), hCiNat1]
  obtain ⟨f3, st3, hf3, hs3, hp3, hm3, r3⟩ :=
    exec_loadCmStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cZLen f2 st2 hp2
      (by dsimp only; rw [hCiNat2]; exact cok_lt_ord (by unfold Hop3ProdRam.circMeta CmOff.ZERO_LEN Hop3ProdRam.maxCirc at *; omega)) r2
  have hm3' : st3.mem = memWrite st2.mem (Hop3ProdRam.t 13) (GoldilocksExt5.embed (Goldilocks.ofNat zLen)) := by
    rw [hm3, hCiNat2, show 16 * ci + (Hop3ProdRam.circMeta + CmOff.ZERO_LEN) = Hop3ProdRam.circMeta + 16 * ci + CmOff.ZERO_LEN by omega,
        hm2', memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.ZERO_LEN Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        hm1, memWrite_ne (by unfold Hop3ProdRam.circMeta CmOff.ZERO_LEN Hop3ProdRam.t Hop3ProdRam.tBase; omega), hCirc0.cm_zeroLen]; rfl
  obtain ⟨f4, st4, hf4, hs4, hp4, ⟨hm4, _⟩, r4⟩ := exec_moviStoreR0Abs (cok_lt_ord (by decide)) cZi0 f3 st3 hp3 trivial r3
  let Inv : Nat → VmState → Prop := fun i st =>
    i ≤ zLen ∧
    st.mem (Hop3ProdRam.t 9) = zerosFoldPrefix c.graph.zeros buf alpha i ∧
    st.mem (Hop3ProdRam.t 12) = GoldilocksExt5.embed (Goldilocks.ofNat zOff) ∧
    st.mem (Hop3ProdRam.t 13) = GoldilocksExt5.embed (Goldilocks.ofNat zLen) ∧
    st.mem (Hop3ProdRam.t 14) = GoldilocksExt5.embed (Goldilocks.ofNat i) ∧
    MemAgreeOn Frame st0.mem st.mem
  have hLoop : ∀ (rem i : Nat), i + rem = zLen →
      ExecLeadsP prog pubIo memSize tape 11003 11066 (Inv i)
        (fun _ stEnd =>
          stEnd.mem (Hop3ProdRam.t 9) = zerosFoldPrefix c.graph.zeros buf alpha zLen ∧
          MemAgreeOn Frame st0.mem stEnd.mem) := by
    intro rem
    induction rem with
    | zero =>
      intro i hi f st hp ⟨_, hComp, _, hT13, hT14, hFr⟩ run
      have hiEq : i = zLen := by omega
      subst hiEq
      obtain ⟨fg, stg, hfg, hsg, hmg, rung, hbr⟩ :=
        exec_guardBeq (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) (by decide) cGuard hp run
      rcases hbr with ⟨_, hpcg⟩ | ⟨hne, _⟩
      · exact ⟨fg, stg, hfg, hsg, hpcg, ⟨by rw [hmg, hComp], fun a ha => by rw [hmg, hFr a ha]⟩, rung⟩
      · rw [hT14, hT13] at hne; exact False.elim (hne rfl)
    | succ rem ih =>
      intro i hi f st hp ⟨_, hComp, hT12, hT13, hT14, hFr⟩ run
      have hiLt : i < zLen := by omega
      obtain ⟨fg, stg, hfg, hsg, hmg, rung, hbr⟩ :=
        exec_guardBeq (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) (by decide) cGuard hp run
      rcases hbr with ⟨heq, _⟩ | ⟨_, hpcg⟩
      · rw [hT14, hT13] at heq
        have := gl_ofNat_inj_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxZeros at *; omega))
          (cok_lt_ord (by unfold Hop3ProdRam.maxZeros at *; omega)) heq
        omega
      obtain ⟨fa1, sa1, hfa1, hsa1, hpa1, hma1, ra1⟩ :=
        exec_addAddrStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) (cok_lt_ord (by decide))
          cAdd fg stg hpcg trivial rung
      have hma1' : sa1.mem = memWrite st.mem (Hop3ProdRam.t 15) (GoldilocksExt5.embed (Goldilocks.ofNat (zOff + i))) := by
        rw [hma1, hmg, hT14, hT12]; simp only [GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_comm]
      have hziNat : (sa1.mem (Hop3ProdRam.t 15)).c0.toNat = zOff + i := by
        rw [hma1', memWrite_same]; exact gl_toNat_ofNat_of_lt (cok_lt_ord (by unfold Hop3ProdRam.maxZeros at *; omega))
      obtain ⟨hzLt, hzMem⟩ := hCirc0.zeros_ok i hiLt
      set zIdx := c.graph.zeros[i]'hiLt
      obtain ⟨fa2, sa2, hfa2, hsa2, hpa2, hma2, ra2⟩ :=
        exec_loadIdxStoreR0Abs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cLdZ fa1 sa1 hpa1
          (by dsimp only; rw [hziNat]; exact cok_lt_ord (by unfold Hop3ProdRam.zeros Hop3ProdRam.maxZeros at *; omega)) ra1
      have hma2' : sa2.mem = memWrite st.mem (Hop3ProdRam.t 15) (GoldilocksExt5.embed (Goldilocks.ofNat zIdx)) := by
        have hzAt : sa1.mem (zOff + i + Hop3ProdRam.zeros) = GoldilocksExt5.embed (Goldilocks.ofNat zIdx) := by
          rw [hma1', memWrite_ne (by unfold Hop3ProdRam.zeros Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              show zOff + i + Hop3ProdRam.zeros = Hop3ProdRam.zeros + zOff + i by omega,
              hFr _ (by unfold Frame Hop3ProdRam.zeros Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
          exact hzMem
        have hOv : memWrite (memWrite st.mem (Hop3ProdRam.t 15) (GoldilocksExt5.embed (Goldilocks.ofNat (zOff + i))))
            (Hop3ProdRam.t 15) (GoldilocksExt5.embed (Goldilocks.ofNat zIdx)) =
            memWrite st.mem (Hop3ProdRam.t 15) (GoldilocksExt5.embed (Goldilocks.ofNat zIdx)) := by
          funext a; by_cases h : a = Hop3ProdRam.t 15 <;> simp [memWrite, h]
        rw [hma2, hziNat, hzAt, hma1']; exact hOv
      have hzIdxNat : (sa2.mem (Hop3ProdRam.t 15)).c0.toNat = zIdx := by
        rw [hma2', memWrite_same]; exact gl_toNat_ofNat_of_lt (cok_lt_ord (by have := hCirc0.nodeOff_bound; unfold Hop3ProdRam.maxNodes at *; omega))
      obtain ⟨fa3, sa3, hfa3, hsa3, hpa3, hma3, ra3⟩ :=
        exec_loadIdxStoreAbs (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) cLdN fa2 sa2 hpa2
          (by dsimp only; rw [hzIdxNat]; exact cok_lt_ord (by have := hCirc0.nodeOff_bound; unfold Hop3ProdRam.nodeH Hop3ProdRam.maxNodes at *; omega)) ra2
      have hma3' : sa3.mem = memWrite sa2.mem (Hop3ProdRam.t 16) (buf.getD zIdx 0) := by
        have hNdAt : sa2.mem (zIdx + Hop3ProdRam.nodeH) = buf.getD zIdx 0 := by
          rw [hma2', memWrite_ne (by unfold Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega),
              show zIdx + Hop3ProdRam.nodeH = Hop3ProdRam.nodeH + zIdx by omega,
              hFr _ (by unfold Frame Hop3ProdRam.nodeH Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
          exact hNodes0 zIdx hzLt
        rw [hma3, hzIdxNat, hNdAt]
      obtain ⟨fa4, sa4, hfa4, hsa4, hpa4, hma4, ra4⟩ :=
        exec_hornerStep (cok_lt_ord (by decide)) (cok_lt_ord (by decide)) (cok_lt_ord (by decide))
          cHorn fa3 sa3 hpa3 trivial ra3
      obtain ⟨fa5, sa5, hfa5, hsa5, hpa5, hma5, ra5⟩ :=
        exec_incAddrJmp (cok_lt_ord (by decide)) (by decide) cInc' fa4 sa4 hpa4 trivial ra4
      have hComp4 : sa4.mem (Hop3ProdRam.t 9) = zerosFoldPrefix c.graph.zeros buf alpha (i + 1) := by
        have hAl3 : sa3.mem Hop3ProdRam.alpha = alpha := by
          rw [hma3', memWrite_ne (by decide), hma2', memWrite_ne (by decide), hFr _ (by unfold Frame; decide), hAlpha0]
        have hC3 : sa3.mem (Hop3ProdRam.t 9) = zerosFoldPrefix c.graph.zeros buf alpha i := by
          rw [hma3', memWrite_ne (by decide), hma2', memWrite_ne (by decide), hComp]
        have hgd : c.graph.zeros.getD i 0 = zIdx := by
          simp [Array.getD, show i < c.graph.zeros.size from hiLt, zIdx]
        rw [hma4, memWrite_same, hC3, hAl3, hma3', memWrite_same]
        rw [zerosFoldPrefix, hgd]; rfl
      have hInvNext : Inv (i + 1) sa5 := by
        refine ⟨by omega,
          by rw [hma5, memWrite_ne (by decide), hComp4],
          by rw [hma5, memWrite_ne (by decide), hma4, memWrite_ne (by decide), hma3', memWrite_ne (by decide), hma2', memWrite_ne (by decide), hT12],
          by rw [hma5, memWrite_ne (by decide), hma4, memWrite_ne (by decide), hma3', memWrite_ne (by decide), hma2', memWrite_ne (by decide), hT13],
          by rw [hma5, memWrite_same, hma4, memWrite_ne (by decide), hma3', memWrite_ne (by decide), hma2', memWrite_ne (by decide), hT14]
             simp only [GoldilocksExt5.embed, gl_add_ofNat_eq],
          fun a ha => by
            rw [hma5, memWrite_ne (by intro h; exact ha.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
                hma4, memWrite_ne ha.1,
                hma3', memWrite_ne (by intro h; exact ha.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
                hma2', memWrite_ne (by intro h; exact ha.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
                hFr a ha]⟩
      obtain ⟨fEnd, stEnd, hfEnd, hsEnd, hpEnd, hPostEnd, rEnd⟩ :=
        ih (i + 1) (by omega) fa5 sa5 hpa5 hInvNext ra5
      exact ⟨fEnd, stEnd, by omega, by omega, hpEnd, hPostEnd, rEnd⟩
  have hInv0 : Inv 0 st4 := by
    refine ⟨Nat.zero_le _,
      by rw [hm4, memWrite_ne (by decide), hm3', memWrite_ne (by decide), hm2', memWrite_ne (by decide), hm1, memWrite_same]; rfl,
      by rw [hm4, memWrite_ne (by decide), hm3', memWrite_ne (by decide), hm2', memWrite_same],
      by rw [hm4, memWrite_ne (by decide), hm3', memWrite_same],
      by rw [hm4, memWrite_same],
      fun a ha => by
        rw [hm4, memWrite_ne (by intro h; exact ha.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
            hm3', memWrite_ne (by intro h; exact ha.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
            hm2', memWrite_ne (by intro h; exact ha.2 (by rw [h]; unfold Hop3ProdRam.t; omega)),
            hm1, memWrite_ne ha.1]⟩
  obtain ⟨fEnd, stEnd, hfEnd, hsEnd, hpEnd, ⟨hCompEnd, hFrEnd⟩, rEnd⟩ :=
    hLoop zLen 0 (Nat.zero_add zLen) f4 st4 hp4 hInv0 r4
  exact ⟨fEnd, stEnd, by omega, by omega, hpEnd,
    ⟨hCompEnd.trans (constraintValues_foldl_eq c.graph buf alpha).symm, hFrEnd⟩, rEnd⟩

end CokNodesProofs

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_subExt5Pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_subExt5Pow2

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_p4CokHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_p4CokHeader

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_p4CokNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_p4CokNodes

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_p4CokZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_p4CokZeros

end Cryptix.CertiWHIR.Exec.Hop3Rom
