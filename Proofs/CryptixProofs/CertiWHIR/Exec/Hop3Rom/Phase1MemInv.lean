import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Fri
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Blake2bPushDigest

/-!
# `Hop 3` Phase 1 & Phase 2 RAM Invariants and Algebraic Bridge Lemmas (`Phase1MemInv`)

Defines the exact `Hop3RamLayout` circuit metadata offsets (`CmOff`, matching
`whir-prover/src/hop3_v7_aggr_air.rs:640-657` 1-for-1), the packed `node_meta` / `lkp_meta`
RAM encodings, the full Phase 1 decoded-system RAM invariant `Hop3Phase1MemInv`, and the
pure algebraic helper lemmas connecting RAM representations to `v7VkDigestPreimage`,
`v7VkAuthPreimageOf`, `Circuit.quotientDegree`, `lookupGroups`, and `Admissible.fixedActiveOk`.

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

/- Exact circuit metadata offsets inside `circ_meta[16 * ci + off]`, matching
`whir-prover/src/hop3_v7_aggr_air.rs:640-657` 1-for-1. -/
namespace CmOff
def MAIN_W     : Nat := 0
def PREP_W     : Nat := 1
def PREP_H     : Nat := 2
def MAX_DEG    : Nat := 3
def LKP_GSIZE  : Nat := 4
def NODE_OFF   : Nat := 5
def NODE_LEN   : Nat := 6
def LKP_PREF   : Nat := 7
def ZERO_OFF   : Nat := 8
def ZERO_LEN   : Nat := 9
def LKP_OFF    : Nat := 10
def LKP_LEN    : Nat := 11
def PREP_IDX   : Nat := 12
def USER_MAX   : Nat := 13
def PREP_LOG_H : Nat := 14
def QD         : Nat := 15
end CmOff

/-- Exact `Node Goldilocks` tag code matching `v7VkDigestPreimage` (`Hop3Air.lean:251-262`). -/
def v7NodeTag : Node Goldilocks → Nat
  | .const _      => 0
  | .var _        => 1
  | .pub _        => 2
  | .isFirstRow   => 3
  | .isLastRow    => 4
  | .isTransition => 5
  | .add _ _      => 6
  | .sub _ _      => 7
  | .mul _ _      => 8
  | .neg _        => 9

/-- Exact RAM cell encoding of a `Node Goldilocks` at `node_meta[nodeOff + i]`:
`[tag, a0_or_src_or_cidx, a1_or_next, col, deg]`, with `const_pool[cidx] = a` for `.const a`. -/
def NodeCellOk (mem : Nat → GoldilocksExt5) (cell : GoldilocksExt5)
    (nd : Node Goldilocks) (deg : Nat) : Prop :=
  cell.c4 = Goldilocks.ofNat deg ∧ deg < 1024 ∧
  match nd with
  | .const a =>
    cell.c0 = Goldilocks.ofNat 0 ∧
    ∃ cidx < Hop3ProdRam.maxConsts,
      cell.c1 = Goldilocks.ofNat cidx ∧
      (mem (Hop3ProdRam.constPool + cidx)).c0 = a
  | .var col =>
    cell.c0 = Goldilocks.ofNat 1 ∧
    cell.c1 = Goldilocks.ofNat (v7SourceCode col.source) ∧
    cell.c2 = Goldilocks.ofNat (if col.next then 1 else 0) ∧
    cell.c3 = Goldilocks.ofNat col.index ∧
    col.index < Hop3ProdRam.maxWidth
  | .pub idx =>
    cell.c0 = Goldilocks.ofNat 2 ∧
    cell.c1 = Goldilocks.ofNat idx ∧ idx < 20
  | .isFirstRow => cell.c0 = Goldilocks.ofNat 3
  | .isLastRow => cell.c0 = Goldilocks.ofNat 4
  | .isTransition => cell.c0 = Goldilocks.ofNat 5
  | .add a b =>
    cell.c0 = Goldilocks.ofNat 6 ∧
    cell.c1 = Goldilocks.ofNat a ∧ cell.c2 = Goldilocks.ofNat b ∧
    a < Hop3ProdRam.maxNodes ∧ b < Hop3ProdRam.maxNodes
  | .sub a b =>
    cell.c0 = Goldilocks.ofNat 7 ∧
    cell.c1 = Goldilocks.ofNat a ∧ cell.c2 = Goldilocks.ofNat b ∧
    a < Hop3ProdRam.maxNodes ∧ b < Hop3ProdRam.maxNodes
  | .mul a b =>
    cell.c0 = Goldilocks.ofNat 8 ∧
    cell.c1 = Goldilocks.ofNat a ∧ cell.c2 = Goldilocks.ofNat b ∧
    a < Hop3ProdRam.maxNodes ∧ b < Hop3ProdRam.maxNodes
  | .neg a =>
    cell.c0 = Goldilocks.ofNat 9 ∧
    cell.c1 = Goldilocks.ofNat a ∧ a < Hop3ProdRam.maxNodes

/-- Exact RAM cell encoding of a `Lookup` at `lkp_meta[lkpOff + j]`:
`[mult_node, arg_off, arg_len, 0, 0]` with `lkp_args[arg_off + k] = l.args[k]`. -/
def LookupCellOk (mem : Nat → GoldilocksExt5) (cell : GoldilocksExt5) (l : Lookup) : Prop :=
  ∃ argOff : Nat,
    argOff + l.args.size ≤ Hop3ProdRam.maxLkpArgs ∧
    l.multiplicity < Hop3ProdRam.maxNodes ∧
    cell.c0 = Goldilocks.ofNat l.multiplicity ∧
    cell.c1 = Goldilocks.ofNat argOff ∧
    cell.c2 = Goldilocks.ofNat l.args.size ∧
    ∀ k (hk : k < l.args.size),
      l.args[k]'hk < Hop3ProdRam.maxNodes ∧
      mem (Hop3ProdRam.lkpArgs + argOff + k) = GoldilocksExt5.embed (Goldilocks.ofNat (l.args[k]'hk))

/-- Circuit pool offsets read directly from `circ_meta[16 * ci + ...]`. -/
abbrev circNodeOff (mem : Nat → GoldilocksExt5) (ci : Nat) : Nat :=
  (mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_OFF)).c0.toNat

abbrev circZeroOff (mem : Nat → GoldilocksExt5) (ci : Nat) : Nat :=
  (mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.ZERO_OFF)).c0.toNat

abbrev circLkpOff (mem : Nat → GoldilocksExt5) (ci : Nat) : Nat :=
  (mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_OFF)).c0.toNat

/-- Exact RAM representation of one circuit `c = sys.circuits[ci]` at `circ_meta[16 * ci + ...]`. -/
structure Hop3CircuitRamInv (mem : Nat → GoldilocksExt5) (fri : FriParams)
    (ci : Nat) (c : Circuit Goldilocks) (prepIdxOpt : Option Nat)
    (lkpPref userMax : Nat) : Prop where
  nodeOff_bound : circNodeOff mem ci + c.graph.nodes.size ≤ Hop3ProdRam.maxNodes
  zeroOff_bound : circZeroOff mem ci + c.graph.zeros.size ≤ Hop3ProdRam.maxZeros
  lkpOff_bound : circLkpOff mem ci + c.graph.lookups.size ≤ Hop3ProdRam.maxLookups
  mainW_pos : 1 ≤ c.mainWidth
  mainW_le : c.mainWidth ≤ Hop3ProdRam.maxWidth
  prepW_le : c.preprocessedWidth ≤ Hop3ProdRam.maxWidth
  maxDeg_lt : c.maxConstraintDegree < 1024
  gsize_pos : 1 ≤ c.lookupGroupSize
  gsize_le : c.lookupGroupSize ≤ 8
  lkpPref_le : lkpPref ≤ c.graph.nodes.size
  userMax_lt : userMax < 1024
  s2w_eq : c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * 5
  s2w_le : c.stage2Width ≤ Hop3ProdRam.maxWidth
  cc_eq : c.constraintCount = c.graph.zeros.size + c.stage2Width
  qd_le_blowup : c.quotientDegree ≤ 2 ^ fri.logBlowup
  qd_mul5_le : c.quotientDegree * 5 ≤ Hop3ProdRam.maxWidth
  prep_spec :
    (c.preprocessedHeight = 0 ∧ c.preprocessedWidth = 0 ∧ prepIdxOpt = none ∧
      mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_IDX) = GoldilocksExt5.embed (Goldilocks.ofNat 0xFFFF) ∧
      mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_LOG_H) = GoldilocksExt5.embed (Goldilocks.ofNat 0)) ∨
    (∃ prepLogH ridx : Nat,
      1 ≤ c.preprocessedWidth ∧
      c.preprocessedHeight = 2 ^ prepLogH ∧
      fri.logFinalPolyLen ≤ prepLogH ∧
      prepLogH + fri.logBlowup ≤ 32 ∧
      prepIdxOpt = some ridx ∧ ridx < Hop3ProdRam.maxCirc ∧
      mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_IDX) = GoldilocksExt5.embed (Goldilocks.ofNat ridx) ∧
      mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_LOG_H) = GoldilocksExt5.embed (Goldilocks.ofNat prepLogH))
  cm_mainW : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.MAIN_W) = GoldilocksExt5.embed (Goldilocks.ofNat c.mainWidth)
  cm_prepW : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_W) = GoldilocksExt5.embed (Goldilocks.ofNat c.preprocessedWidth)
  cm_prepH : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.PREP_H) = GoldilocksExt5.embed (Goldilocks.ofNat c.preprocessedHeight)
  cm_maxDeg : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.MAX_DEG) = GoldilocksExt5.embed (Goldilocks.ofNat c.maxConstraintDegree)
  cm_gsize : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_GSIZE) = GoldilocksExt5.embed (Goldilocks.ofNat c.lookupGroupSize)
  cm_nodeOff : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_OFF) = GoldilocksExt5.embed (Goldilocks.ofNat (circNodeOff mem ci))
  cm_nodeLen : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.NODE_LEN) = GoldilocksExt5.embed (Goldilocks.ofNat c.graph.nodes.size)
  cm_lkpPref : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_PREF) = GoldilocksExt5.embed (Goldilocks.ofNat lkpPref)
  cm_zeroOff : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.ZERO_OFF) = GoldilocksExt5.embed (Goldilocks.ofNat (circZeroOff mem ci))
  cm_zeroLen : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.ZERO_LEN) = GoldilocksExt5.embed (Goldilocks.ofNat c.graph.zeros.size)
  cm_lkpOff : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_OFF) = GoldilocksExt5.embed (Goldilocks.ofNat (circLkpOff mem ci))
  cm_lkpLen : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.LKP_LEN) = GoldilocksExt5.embed (Goldilocks.ofNat c.graph.lookups.size)
  cm_userMax : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.USER_MAX) = GoldilocksExt5.embed (Goldilocks.ofNat userMax)
  cm_qd : mem (Hop3ProdRam.circMeta + 16 * ci + CmOff.QD) = GoldilocksExt5.embed (Goldilocks.ofNat c.quotientDegree)
  nodes_ok : ∀ i (hi : i < c.graph.nodes.size),
    ∃ deg, NodeCellOk mem (mem (Hop3ProdRam.nodeMeta + circNodeOff mem ci + i)) (c.graph.nodes[i]'hi) deg
  zeros_ok : ∀ i (hi : i < c.graph.zeros.size),
    c.graph.zeros[i]'hi < c.graph.nodes.size ∧
    mem (Hop3ProdRam.zeros + circZeroOff mem ci + i) = GoldilocksExt5.embed (Goldilocks.ofNat (c.graph.zeros[i]'hi))
  lookups_ok : ∀ j (hj : j < c.graph.lookups.size),
    LookupCellOk mem (mem (Hop3ProdRam.lkpMeta + circLkpOff mem ci + j)) (c.graph.lookups[j]'hj)

def Hop3CircuitRamInv.nodeOff {mem fri ci c prepIdxOpt lkpPref userMax}
    (_ : Hop3CircuitRamInv mem fri ci c prepIdxOpt lkpPref userMax) : Nat := circNodeOff mem ci

def Hop3CircuitRamInv.zeroOff {mem fri ci c prepIdxOpt lkpPref userMax}
    (_ : Hop3CircuitRamInv mem fri ci c prepIdxOpt lkpPref userMax) : Nat := circZeroOff mem ci

def Hop3CircuitRamInv.lkpOff {mem fri ci c prepIdxOpt lkpPref userMax}
    (_ : Hop3CircuitRamInv mem fri ci c prepIdxOpt lkpPref userMax) : Nat := circLkpOff mem ci

/-- Full Phase 1 decoded-system RAM invariant right before `p1_vk_hash`. -/
structure Hop3Phase1MemInv (mem : Nat → GoldilocksExt5)
    (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta) : Prop where
  fri_ok : Hop3FriRamInv mem sys.fri
  maxLogDeg_eq : sys.maxLogDegree = 32 - sys.fri.logBlowup
  ncirc_pos : 1 ≤ sys.circuits.size
  ncirc_le : sys.circuits.size ≤ Hop3ProdRam.maxCirc
  prepIdx_size : sys.preprocessedIndices.size = sys.circuits.size
  lkpPref_size : vkMeta.lookupPrefixLens.size = sys.circuits.size
  userMax_size : vkMeta.userMaxes.size = sys.circuits.size
  mem_nCirc : mem Hop3ProdRam.nCirc = GoldilocksExt5.embed (Goldilocks.ofNat sys.circuits.size)
  circuits_ok : ∀ ci (hci : ci < sys.circuits.size),
    Hop3CircuitRamInv mem sys.fri ci (sys.circuits[ci]'hci)
      (sys.preprocessedIndices.getD ci none)
      (vkMeta.lookupPrefixLens.getD ci (sys.circuits[ci]'hci).graph.nodes.size)
      (vkMeta.userMaxes.getD ci 0)
  prepCommit_ok :
    match sys.preprocessedCommit with
    | none =>
      mem Hop3ProdRam.hasPrep = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
      ∀ ci < sys.circuits.size, sys.preprocessedIndices.getD ci none = none
    | some pc =>
      mem Hop3ProdRam.hasPrep = GoldilocksExt5.embed (Goldilocks.ofNat 1) ∧
      DigestLimbsAt mem Hop3ProdRam.prepCommit pc ∧
      ∃ ci < sys.circuits.size, (sys.preprocessedIndices.getD ci none).isSome

/-! ## Algebraic Helper Lemmas for `lookupGroups`, `quotientDegree`, `fixedActiveOk` -/

/-- Exact equivalence of the repeated-subtraction `s2_w` loop in `p1_circ_loop`/`p1_vh_circ`
with `Cryptix.CertiFRI.Stark.lookupGroups lkpLen gsize`. -/
theorem lookupGroups_eq_div_succ {lkpLen gsize : Nat} (hg : 1 ≤ gsize) :
    lookupGroups lkpLen gsize = if lkpLen = 0 then 1 else (lkpLen - 1) / gsize + 1 := by
  unfold lookupGroups
  have hmax : max gsize 1 = gsize := Nat.max_eq_left hg
  rw [hmax]
  by_cases h0 : lkpLen = 0
  · subst h0
    have hdiv : (gsize - 1) / gsize = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  · have hadd : lkpLen + (gsize - 1) = (lkpLen - 1) + 1 * gsize := by omega
    rw [hadd, Nat.add_mul_div_right _ _ (by omega)]
    simp only [h0, ↓reduceIte]
    have hge1 : 1 ≤ (lkpLen - 1) / gsize + 1 := Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.max_eq_left hge1

/-- Exact characterization of `Circuit.quotientDegree`:
if `maxDeg ≤ 2` then `1`; otherwise the least power of `2` that is `≥ maxDeg - 1`. -/
theorem quotientDegree_eq_of_pow2 {c : Circuit Goldilocks} {k : Nat}
    (hk : c.maxConstraintDegree ≤ 2 → k = 0)
    (hgt : 2 < c.maxConstraintDegree →
      2 ^ k ≥ c.maxConstraintDegree - 1 ∧ (k = 0 ∨ 2 ^ (k - 1) < c.maxConstraintDegree - 1)) :
    c.quotientDegree = 2 ^ k := by
  unfold Circuit.quotientDegree
  by_cases h2 : c.maxConstraintDegree ≤ 2
  · have hk0 := hk h2
    subst hk0
    have hm : max c.maxConstraintDegree 2 - 1 = 1 := by omega
    rw [hm, Nat.nextPowerOfTwo_eq_iff]
    exact ⟨le_refl _, ⟨0, rfl⟩, fun m hm1 _ => hm1⟩
  · have hm : max c.maxConstraintDegree 2 - 1 = c.maxConstraintDegree - 1 := by omega
    rw [hm, Nat.nextPowerOfTwo_eq_iff]
    have ⟨hge, hmin⟩ := hgt (by omega)
    refine ⟨hge, ⟨k, rfl⟩, fun m hnm ⟨j, hj⟩ => ?_⟩
    subst hj
    rcases hmin with rfl | hlt
    · simp at hge; omega
    · have hkj : k ≤ j := by
        by_contra hlt'
        have hle : j ≤ k - 1 := by omega
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
        omega
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hkj

/-- Direct proof of `Admissible.fixedActiveOk sys preamble = true` from the Phase 2
`p2_act_zero` invariant (`active[ci] = false → prep_h[ci] = 0`). -/
theorem fixedActiveOk_of_phase2 {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
    (hPrepEq : ∀ ci < sys.circuits.size,
      (sys.preprocessedIndices.getD ci none).isSome ↔ (sys.circuits.getD ci default).preprocessedHeight ≠ 0)
    (hAct : ∀ hdr ∈ pre.headers, ∀ ci < sys.circuits.size,
      hdr.active.getD ci false = false → (sys.circuits.getD ci default).preprocessedHeight = 0) :
    Admissible.fixedActiveOk sys pre = true := by
  unfold Admissible.fixedActiveOk
  rw [Array.all_eq_true_iff_forall_mem]
  intro hdr hmem
  rw [List.all_eq_true]
  intro ci hci
  rw [List.mem_range] at hci
  simp only [Admissible.hasFixed, Bool.or_eq_true, Bool.not_eq_true']
  cases ha : hdr.active.getD ci false
  · right
    have hp0 := hAct hdr hmem ci hci ha
    have hnone : (sys.preprocessedIndices.getD ci none).isSome = false := by
      cases hs : (sys.preprocessedIndices.getD ci none).isSome
      · rfl
      · exact False.elim (((hPrepEq ci hci).mp hs) hp0)
    unfold Array.getD at hnone hp0
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
    exact ⟨hnone, hp0⟩
  · left; rfl

/-- Exact byte-length upper bound for `v7VkDigestPreimage` under `Hop3ProdRam` caps (`< 2^32`). -/
theorem v7VkDigestPreimage_size_lt (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
    (hCirc : sys.circuits.size ≤ Hop3ProdRam.maxCirc)
    (hNodes : ∀ c ∈ sys.circuits, c.graph.nodes.size ≤ Hop3ProdRam.maxNodes)
    (hZeros : ∀ c ∈ sys.circuits, c.graph.zeros.size ≤ Hop3ProdRam.maxZeros)
    (hLkps : ∀ c ∈ sys.circuits, c.graph.lookups.size ≤ Hop3ProdRam.maxLookups)
    (hArgs : ∀ c ∈ sys.circuits, ∀ l ∈ c.graph.lookups, l.args.size ≤ Hop3ProdRam.maxLkpArgs) :
    (v7VkDigestPreimage sys vkMeta).data.toList.length + 64 < 2 ^ 32 := by
  have hEncU8 : ∀ n, (Wire.encU8 n).length = 1 := fun _ => rfl
  have hEncU32 : ∀ n, (Wire.encU32 n).length = 4 := fun _ => rfl
  have hEncU64 : ∀ n, (Wire.encU64 n).length = 8 := fun _ => rfl
  have hEncFelt : ∀ a, (Wire.encFelt a).length = 8 := fun _ => rfl
  have hEncMany : ∀ (xs : Array Nat), (Wire.encMany Wire.encU32 xs).length = 4 * xs.size := by
    intro xs
    unfold Wire.encMany
    rw [List.length_flatMap]
    have hList : ∀ l : List Nat, (l.map (fun x => (Wire.encU32 x).length)).sum = 4 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, ih, hEncU32, List.length_cons]
        omega
    simpa [Array.length_toList] using hList xs.toList
  have hNodeLen : ∀ nd : Node Goldilocks,
      (match nd with
       | .const a => Wire.encU8 0 ++ Wire.encFelt a
       | .var col => Wire.encU8 1 ++ Wire.encU8 (v7SourceCode col.source)
           ++ Wire.encU8 (if col.next then 1 else 0) ++ Wire.encU32 col.index
       | .pub idx => Wire.encU8 2 ++ Wire.encU32 idx
       | .isFirstRow => Wire.encU8 3
       | .isLastRow => Wire.encU8 4
       | .isTransition => Wire.encU8 5
       | .add a b => Wire.encU8 6 ++ Wire.encU32 a ++ Wire.encU32 b
       | .sub a b => Wire.encU8 7 ++ Wire.encU32 a ++ Wire.encU32 b
       | .mul a b => Wire.encU8 8 ++ Wire.encU32 a ++ Wire.encU32 b
       | .neg a => Wire.encU8 9 ++ Wire.encU32 a).length ≤ 9 := by
    intro nd; cases nd <;> simp [hEncU8, hEncU32, hEncFelt]
  have hFlatBound : ∀ {α : Type} (l : List α) (f : α → List UInt8) (B : Nat),
      (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
    intro α l f B hB
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := hB a (List.mem_cons_self ..)
      have ht := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      have hmul : (t.length + 1) * B = t.length * B + B := Nat.succ_mul _ _
      omega
  have hZipMem : ∀ {α : Type} (l : List α) (n : Nat) (x : α) (k : Nat), (x, k) ∈ l.zipIdx n → x ∈ l := by
    intro α l
    induction l with
    | nil => intro _ _ _ h; cases h
    | cons a t ih =>
      intro n x k h
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩ | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ _ _ h')
  unfold v7VkDigestPreimage
  simp only [List.length_append, hEncU64, hEncU8]
  have hCircBound : ∀ p ∈ sys.circuits.toList.zipIdx,
      (let (c, i) := p
       Wire.encU64 c.mainWidth ++ Wire.encU64 c.preprocessedWidth ++ Wire.encU64 c.preprocessedHeight
         ++ Wire.encU64 c.graph.lookups.size ++ Wire.encU64 c.stage2Width ++ Wire.encU64 20
         ++ Wire.encU64 c.lookupGroupSize ++ Wire.encU64 c.constraintCount ++ Wire.encU64 c.maxConstraintDegree
         ++ Wire.encU64 (vkMeta.lookupPrefixLens.getD i c.graph.nodes.size)
         ++ Wire.encU32 (vkMeta.userMaxes.getD i 0)
         ++ Wire.encU64 c.graph.nodes.size
         ++ (c.graph.nodes.toList.flatMap fun (nd : Node Goldilocks) => match nd with
           | .const a => Wire.encU8 0 ++ Wire.encFelt a
           | .var col => Wire.encU8 1 ++ Wire.encU8 (v7SourceCode col.source)
               ++ Wire.encU8 (if col.next then 1 else 0) ++ Wire.encU32 col.index
           | .pub idx => Wire.encU8 2 ++ Wire.encU32 idx
           | .isFirstRow => Wire.encU8 3
           | .isLastRow => Wire.encU8 4
           | .isTransition => Wire.encU8 5
           | .add a b => Wire.encU8 6 ++ Wire.encU32 a ++ Wire.encU32 b
           | .sub a b => Wire.encU8 7 ++ Wire.encU32 a ++ Wire.encU32 b
           | .mul a b => Wire.encU8 8 ++ Wire.encU32 a ++ Wire.encU32 b
           | .neg a => Wire.encU8 9 ++ Wire.encU32 a)
         ++ Wire.encU64 c.graph.zeros.size ++ Wire.encMany Wire.encU32 c.graph.zeros
         ++ Wire.encU64 c.graph.lookups.size
         ++ (c.graph.lookups.toList.flatMap fun (l : Lookup) =>
           Wire.encU32 l.multiplicity ++ Wire.encU64 l.args.size ++ Wire.encMany Wire.encU32 l.args)).length ≤ 5000000 := by
    intro ⟨c, i⟩ hmem
    have hc : c ∈ sys.circuits := Array.mem_def.mpr (hZipMem sys.circuits.toList 0 c i hmem)
    have hN := hNodes c hc
    have hZ := hZeros c hc
    have hL := hLkps c hc
    have hNf := hFlatBound c.graph.nodes.toList _ 9 (fun nd _ => hNodeLen nd)
    have hLf := hFlatBound c.graph.lookups.toList
      (fun (l : Lookup) => Wire.encU32 l.multiplicity ++ Wire.encU64 l.args.size ++ Wire.encMany Wire.encU32 l.args)
      (12 + 4 * Hop3ProdRam.maxLkpArgs) (fun l hl => by
        have hAl := hArgs c hc l (Array.mem_def.mpr hl)
        simp only [List.length_append, hEncU32, hEncU64, hEncMany]
        omega)
    simp only [List.length_append, hEncU64, hEncU32, hEncMany]
    simp only [Array.length_toList] at hNf hLf
    unfold Hop3ProdRam.maxNodes Hop3ProdRam.maxZeros Hop3ProdRam.maxLookups Hop3ProdRam.maxLkpArgs at *
    omega
  have hAll := hFlatBound (sys.circuits.toList.zipIdx) _ 5000000 hCircBound
  simp only [List.length_zipIdx, Array.length_toList] at hAll
  unfold Hop3ProdRam.maxCirc at hCirc
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hAll _) _) (by omega)

/-- Exact byte-length bound for `v7VkAuthPreimageOf`: `≤ 129 + 24 * 32 + 64 = 961 < 2^32`. -/
theorem v7VkAuthPreimageOf_size_lt (sys : System Goldilocks Digest64) (vkDig : Digest64)
    (hCirc : sys.circuits.size ≤ Hop3ProdRam.maxCirc) :
    (v7VkAuthPreimageOf sys vkDig).data.toList.length + 64 < 2 ^ 32 := by
  have hEncU8 : ∀ n, (Wire.encU8 n).length = 1 := fun _ => rfl
  have hEncU64 : ∀ n, (Wire.encU64 n).length = 8 := fun _ => rfl
  have hDigLen : ∀ d : Digest64, d.toBytes.data.toList.length = 64 := fun d => by
    rw [digest64_toBytes_eq_encU64s]
    simp only [List.length_append, hEncU64]
  have hFlatEq : ∀ {α : Type} (l : List α) (f : α → List UInt8),
      (∀ x, (f x).length = 24) → (l.flatMap f).length = 24 * l.length := by
    intro α l f hf
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]
      omega
  unfold v7VkAuthPreimageOf
  cases sys.preprocessedCommit with
  | none =>
    simp only [List.length_append, hDigLen, hEncU8, hEncU64]
    rw [hFlatEq _ _ (fun x => by simp only [List.length_append, hEncU64])]
    simp only [List.length_zipIdx, Array.length_toList]
    unfold Hop3ProdRam.maxCirc at hCirc
    omega
  | some pc =>
    simp only [List.length_append, hDigLen, hEncU8, hEncU64]
    rw [hFlatEq _ _ (fun x => by simp only [List.length_append, hEncU64])]
    simp only [List.length_zipIdx, Array.length_toList]
    unfold Hop3ProdRam.maxCirc at hCirc
    omega

end Cryptix.CertiWHIR.Exec.Hop3Rom
