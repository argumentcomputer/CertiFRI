import Cryptix.CertiFRI.MultiArity
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Fri
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.ProductionRom

/-!
# Hop 3 Phase 4 FRI Schedule Builder (`12734..13512`, plus `12728..12734` init)

Machine-level `ExecLeadsP` certification of the exact `PROG_VERIFY_BATCH_V7` Phase 4
FRI shape histogram, distinct descending log-height table, multi-arity folding schedule,
height-to-round map, and per-matrix level-opening offset builder
(`whir-prover/src/hop3_v7_aggr_air.rs`, `p4_cok_done` .. `p4_hor_done`, PCs `12728..13512`).

## Certified Stages

1. `p4_hz_loop` (`12734..12769`, `35` instrs) & `p4_hz_done` (`12769..12780`, `11` instrs):
   zeros `H_HIST[0..=32]` and initializes `max_w := 0`, `m := 0`.
2. `p4_mscan` (`12780..12891`, `111` instrs) & `p4_mscan_done` (`12891..12908`, `17` instrs):
   scans all `m < shape.flatten.length`, computing `t[7] = maxWidth shape` and
   `H_HIST[h] = heightCount (pointRefs fri.logBlowup shape) h` for all `h ≤ 32`.
3. `p4_dh_loop` (`12908..12990`, `82` instrs):
   scans `h = 32` down to `0`, building `DIST_H[0..dist_cnt] = distinctLogHeights fri.logBlowup shape`
   and `t[8] = maxOpeningsPerHeight fri.logBlowup shape`.
4. `p4_dh_done` (`12990..13116`, `126` instrs):
   checks `dist_cnt ≠ 0`, `maxWidth ≤ 512`, `maxOpeningsPerHeight ≤ 256`,
   `t[5] = logMaxHeight fri.logBlowup shape`, and `fri.logFinalHeight ≤ h` for every matrix height.
5. `p4_fs_loop` (`13116..13379`, `263` instrs) & `p4_fs_done` (`13379..13385`, `6` instrs):
   computes `FRI_ARITIES[0..rounds] = scheduleOfShape fri shape` (`rounds ≤ 12`),
   `FRI_CUM[0..=rounds] = cumLogArity (scheduleOfShape fri shape)`, and establishes
   `scheduleValid fri shape (scheduleOfShape fri shape) = true`.
6. `p4_hor_loop` / `p4_oidx_loop` (`13385..13500`, `115` instrs) & `p4_hor_done` (`13500..13512`, `12` instrs):
   populates `H_TO_R[logMaxH - cumLogArity arities r] = r` and
   `MAT_OIDX_START[m] = matOidxPrefix fri.logBlowup shape.flatten (m.logDegree + lb) m`
   (proven equal to the opening index offset in `levelOpenings`), and sets `t[9] := 0, t[10] := 1`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff)

namespace FriSched

abbrev Mem := Nat → GoldilocksExt5
abbrev cell (n : Nat) : GoldilocksExt5 := GoldilocksExt5.embed (Goldilocks.ofNat n)
abbrev t (k : Nat) : Nat := Hop3ProdRam.t k

/-! ## 1. Pure Schedule, Histogram & Level-Opening Lemmas -/

theorem list_eq_of_pairwise_gt_mem_iff :
    ∀ {l1 l2 : List Nat},
      l1.Pairwise (· > ·) → l2.Pairwise (· > ·) →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, hmem => by
    have hb : b ∈ ([] : List Nat) := (hmem b).mpr List.mem_cons_self
    cases hb
  | a :: as, [], _, _, hmem => by
    have ha : a ∈ ([] : List Nat) := (hmem a).mp List.mem_cons_self
    cases ha
  | a :: as, b :: bs, hp1, hp2, hmem => by
    rw [List.pairwise_cons] at hp1 hp2
    have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
    have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
    have hab : a = b := by
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · have h1 := hp2.1 a ha'
          have h2 := hp1.1 b hb'
          omega
    subst hab
    congr 1
    apply list_eq_of_pairwise_gt_mem_iff hp1.2 hp2.2
    intro x
    have hx := hmem x
    simp only [List.mem_cons] at hx
    constructor
    · intro hxa
      have hne : x ≠ a := fun h => by subst h; exact Nat.lt_irrefl _ (hp1.1 _ hxa)
      rcases hx.mp (.inr hxa) with rfl | hxb
      · exact absurd rfl hne
      · exact hxb
    · intro hxb
      have hne : x ≠ a := fun h => by subst h; exact Nat.lt_irrefl _ (hp2.1 _ hxb)
      rcases hx.mpr (.inr hxb) with rfl | hxa
      · exact absurd rfl hne
      · exact hxa

theorem foldl_max_eq_max_foldr (l : List Nat) (a : Nat) :
    l.foldl max a = max a (l.foldr max 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih]
    omega

theorem foldl_max_zero_eq_foldr (l : List Nat) :
    l.foldl max 0 = l.foldr max 0 := by
  rw [foldl_max_eq_max_foldr]; omega

theorem maxWidth_eq_foldl (shape : ClaimShape) :
    maxWidth shape = (shape.flatten.map (·.width)).foldl max 0 := by
  rw [maxWidth, foldl_max_zero_eq_foldr]

private theorem list_filter_flatMap {α β : Type} (p : β → Bool) (f : α → List β) (l : List α) :
    (l.flatMap f).filter p = l.flatMap (fun a => (f a).filter p) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.filter_append, ih]

private theorem list_length_flatMap {α β : Type} (f : α → List β) (l : List α) :
    (l.flatMap f).length = (l.map fun a => (f a).length).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem filter_replicate_length {α : Type} (p : α → Bool) (n : Nat) (x : α) :
    ((List.replicate n x).filter p).length = if p x then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.filter_cons]
    cases hpx : p x <;> simp [hpx]

private theorem zipIdx_map_fst {α : Type} (l : List α) (i : Nat) :
    (l.zipIdx i).map Prod.fst = l := by
  induction l generalizing i with
  | nil => rfl
  | cons a as ih => simp [List.zipIdx_cons, ih]

private theorem heightCount_flatMap_mats (lb h batch : Nat) (mats : List MatrixShape) (j0 : Nat) :
    ((mats.zipIdx j0).flatMap fun (m, matrix) =>
      (List.replicate m.numPoints (PointRef.mk batch matrix (m.logDegree + lb) m.width)).filter
        (fun q => q.logHeight == h)).length =
      (mats.map fun m => if m.logDegree + lb = h then m.numPoints else 0).sum := by
  induction mats generalizing j0 with
  | nil => simp
  | cons m ms ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    rw [filter_replicate_length, ih (j0 + 1)]
    by_cases heq : m.logDegree + lb = h
    · simp [heq]
    · simp [heq]

private theorem heightCount_pointRefs_aux (lb h : Nat) (shape : ClaimShape) (b0 : Nat) :
    (((shape.zipIdx b0).flatMap fun (mats, batch) =>
      mats.zipIdx.flatMap fun (m, matrix) =>
        List.replicate m.numPoints (PointRef.mk batch matrix (m.logDegree + lb) m.width)).filter
      (fun q => q.logHeight == h)).length =
      (shape.flatten.map fun m => if m.logDegree + lb = h then m.numPoints else 0).sum := by
  induction shape generalizing b0 with
  | nil => simp
  | cons mats rest ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons, List.filter_append, List.length_append,
      List.flatten_cons, List.map_append, List.sum_append]
    rw [list_filter_flatMap, heightCount_flatMap_mats, ih (b0 + 1)]

/-- `heightCount (pointRefs lb shape) h` equals the sum of `m.numPoints` over all matrices
`m ∈ shape.flatten` with `m.logDegree + lb = h`. -/
theorem heightCount_pointRefs (lb : Nat) (shape : ClaimShape) (h : Nat) :
    heightCount (pointRefs lb shape) h =
      (shape.flatten.map fun m => if m.logDegree + lb = h then m.numPoints else 0).sum :=
  heightCount_pointRefs_aux lb h shape 0

theorem heightCount_pointRefs_le_total (lb : Nat) (shape : ClaimShape) (h : Nat) :
    heightCount (pointRefs lb shape) h ≤ (pointRefs lb shape).length :=
  List.length_filter_le _ _

theorem list_sum_pos_iff_exists_pos (l : List Nat) :
    0 < l.sum ↔ ∃ x ∈ l, 0 < x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.mem_cons]
    constructor
    · intro h
      by_cases ha : 0 < a
      · exact ⟨a, .inl rfl, ha⟩
      · obtain ⟨x, hx, hpos⟩ := ih.mp (by omega)
        exact ⟨x, .inr hx, hpos⟩
    · rintro ⟨x, rfl | hx, hpos⟩
      · omega
      · have := ih.mpr ⟨x, hx, hpos⟩; omega

theorem heightCount_ne_zero_iff {lb : Nat} {shape : ClaimShape}
    (hpos : ∀ m ∈ shape.flatten, 1 ≤ m.numPoints) (h : Nat) :
    heightCount (pointRefs lb shape) h ≠ 0 ↔ ∃ m ∈ shape.flatten, m.logDegree + lb = h := by
  rw [heightCount_pointRefs, Nat.ne_zero_iff_zero_lt, list_sum_pos_iff_exists_pos]
  constructor
  · rintro ⟨x, hx, hlt⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    split at hlt
    · next heq => exact ⟨m, hm, heq⟩
    · omega
  · rintro ⟨m, hm, heq⟩
    refine ⟨if m.logDegree + lb = h then m.numPoints else 0, List.mem_map.mpr ⟨m, hm, rfl⟩, ?_⟩
    rw [ite_eq_left heq]
    have := hpos m hm
    omega

/-- Descending list `[n - 1, n - 2, ..., 0]` matching `p4_dh_loop`'s downward scan. -/
def descRange : Nat → List Nat
  | 0 => []
  | n + 1 => n :: descRange n

theorem mem_descRange {n x : Nat} : x ∈ descRange n ↔ x < n := by
  induction n with
  | zero => simp [descRange]
  | succ n ih =>
    simp only [descRange, List.mem_cons, ih]
    omega

theorem descRange_pairwise (n : Nat) : (descRange n).Pairwise (· > ·) := by
  induction n with
  | zero => simp [descRange]
  | succ n ih =>
    rw [descRange, List.pairwise_cons]
    refine ⟨fun y hy => mem_descRange.mp hy, ih⟩

theorem distinctLogHeights_eq_descRange_filter {lb : Nat} {shape : ClaimShape}
    (h32 : ∀ m ∈ shape.flatten, m.logDegree + lb ≤ 32)
    (hpos : ∀ m ∈ shape.flatten, 1 ≤ m.numPoints) :
    distinctLogHeights lb shape =
      (descRange 33).filter (fun h => decide (heightCount (pointRefs lb shape) h ≠ 0)) := by
  apply list_eq_of_pairwise_gt_mem_iff
  · exact distinctLogHeights_pairwise lb shape
  · exact (descRange_pairwise 33).filter _
  · intro x
    rw [mem_distinctLogHeights, List.mem_filter, mem_descRange, decide_eq_true_eq,
      heightCount_ne_zero_iff hpos]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨by have := h32 m hm; omega, ⟨m, hm, rfl⟩⟩
    · exact fun h => h.2

theorem maxOpeningsPerHeight_eq_descRange_foldl {lb : Nat} {shape : ClaimShape}
    (h32 : ∀ m ∈ shape.flatten, m.logDegree + lb ≤ 32) :
    maxOpeningsPerHeight lb shape =
      ((descRange 33).map (heightCount (pointRefs lb shape))).foldl max 0 := by
  rw [foldl_max_zero_eq_foldr, maxOpeningsPerHeight]
  generalize hps : pointRefs lb shape = ps
  have hmem33 : ∀ p ∈ ps, p.logHeight < 33 := by
    intro p hp
    rw [← hps] at hp
    unfold pointRefs at hp
    obtain ⟨⟨mats, b⟩, hmb, hp1⟩ := List.mem_flatMap.mp hp
    obtain ⟨⟨m, j⟩, hmj, hp2⟩ := List.mem_flatMap.mp hp1
    have hpeq := List.eq_of_mem_replicate hp2
    have hm_in_mats : m ∈ mats := by
      have := List.mem_map_of_mem (f := Prod.fst) hmj
      rw [zipIdx_map_fst] at this; exact this
    have hmats_in : mats ∈ shape := by
      have := List.mem_map_of_mem (f := Prod.fst) hmb
      rw [zipIdx_map_fst] at this; exact this
    have hm_flat : m ∈ shape.flatten := List.mem_flatten.mpr ⟨mats, hmats_in, hm_in_mats⟩
    rw [hpeq]; dsimp only
    have := h32 m hm_flat; omega
  have hcount : ∀ p : PointRef, (ps.filter fun q => q.logHeight == p.logHeight).length =
      heightCount ps p.logHeight := fun _ => rfl
  simp only [hcount]
  apply Nat.le_antisymm
  · rcases foldr_max_eq_zero_or_mem (ps.map fun p => heightCount ps p.logHeight) with h0 | hm
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨p, hp, hx⟩ := List.mem_map.mp hm
      rw [← hx]
      exact le_foldr_max_of_mem (List.mem_map.mpr ⟨p.logHeight, mem_descRange.mpr (hmem33 p hp), rfl⟩)
  · rcases foldr_max_eq_zero_or_mem ((descRange 33).map (heightCount ps)) with h0 | hm
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨h, _, hx⟩ := List.mem_map.mp hm
      rw [← hx]
      by_cases hc : heightCount ps h = 0
      · rw [hc]; exact Nat.zero_le _
      · obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hc)
        simp only [List.mem_filter, beq_iff_eq] at hq
        rw [← hq.2]
        exact le_foldr_max_of_mem (List.mem_map_of_mem hq.1)

theorem foldScheduleFrom_fuel_irrel {logFinalHeight maxLogArity : Nat} (hcap : 0 < maxLogArity) :
    ∀ {f1 f2 logHeight : Nat} {pending : List Nat},
      logHeight - logFinalHeight ≤ f1 → logHeight - logFinalHeight ≤ f2 →
      pending.Pairwise (· > ·) → (∀ x ∈ pending, x < logHeight) →
      foldScheduleFrom logFinalHeight maxLogArity f1 logHeight pending =
      foldScheduleFrom logFinalHeight maxLogArity f2 logHeight pending := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 logHeight pending hf1 hf2 _ _
    have hle : logHeight ≤ logFinalHeight := by omega
    cases f2 with
    | zero => rfl
    | succ f2 => simp [foldScheduleFrom, hle]
  | succ f1 ih =>
    intro f2 logHeight pending hf1 hf2 hsorted hbelow
    cases f2 with
    | zero =>
      have hle : logHeight ≤ logFinalHeight := by omega
      simp [foldScheduleFrom, hle]
    | succ f2 =>
      unfold foldScheduleFrom
      by_cases hle : logHeight ≤ logFinalHeight
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        set a := logArityForRound logHeight pending.head? logFinalHeight maxLogArity
        have hpos : 0 < a := logArityForRound_pos (by omega) hcap fun next hnext =>
          hbelow next (List.mem_of_mem_head? hnext)
        have htarget : a ≤ logHeight - logFinalHeight :=
          logArityForRound_le_toTarget logHeight pending.head? logFinalHeight maxLogArity
        congr 1
        have hpend : (if pending.head? = some (logHeight - a) then pending.tail else pending).Pairwise (· > ·) ∧
            ∀ x ∈ (if pending.head? = some (logHeight - a) then pending.tail else pending), x < logHeight - a := by
          cases pending with
          | nil => simp
          | cons next rest =>
            have hnext : a ≤ logHeight - next :=
              logArityForRound_le_toNext logHeight next logFinalHeight maxLogArity
            have hlt := hbelow next List.mem_cons_self
            rw [List.pairwise_cons] at hsorted
            simp only [List.head?_cons, List.tail_cons, Option.some.injEq]
            split
            · refine ⟨hsorted.2, fun x hx => ?_⟩
              have := hsorted.1 x hx; omega
            · next hne =>
              refine ⟨List.pairwise_cons.mpr hsorted, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · have := hsorted.1 x hx; omega
        exact ih (by omega) (by omega) hpend.1 hpend.2

/-- Prefix count of opening points among the first `k` flattened matrices having log-height `h`. -/
def matOidxPrefix (lb : Nat) (mats : List MatrixShape) (h k : Nat) : Nat :=
  ((mats.take k).map fun ms => if ms.logDegree + lb = h then ms.numPoints else 0).sum

/-- Total number of opening points among the first `k` flattened matrices. -/
def matPtOffPrefix (mats : List MatrixShape) (k : Nat) : Nat :=
  ((mats.take k).map (·.numPoints)).sum

private theorem openingRefs_go_map_logHeight (ps : List PointRef) (pIdx vStart : Nat) :
    (openingRefs.go ps pIdx vStart).map (·.logHeight) = ps.map (·.logHeight) := by
  induction ps generalizing pIdx vStart with
  | nil => rfl
  | cons p ps ih => simp [openingRefs.go, ih]

private theorem pointRefs_map_logHeight_aux (lb : Nat) (shape : ClaimShape) (b0 : Nat) :
    ((shape.zipIdx b0).flatMap fun (mats, batch) =>
      mats.zipIdx.flatMap fun (m, matrix) =>
        List.replicate m.numPoints (PointRef.mk batch matrix (m.logDegree + lb) m.width)).map (·.logHeight) =
      shape.flatten.flatMap fun m => List.replicate m.numPoints (m.logDegree + lb) := by
  induction shape generalizing b0 with
  | nil => rfl
  | cons mats rest ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.flatten_cons, List.flatMap_append]
    rw [ih (b0 + 1)]
    congr 1
    clear ih rest
    generalize (0 : Nat) = j0
    induction mats generalizing j0 with
    | nil => rfl
    | cons m ms ihm =>
      simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.map_replicate, ihm]

theorem openingRefs_map_logHeight (lb : Nat) (shape : ClaimShape) :
    (openingRefs lb shape).map (·.logHeight) =
      shape.flatten.flatMap fun m => List.replicate m.numPoints (m.logDegree + lb) := by
  unfold openingRefs
  rw [openingRefs_go_map_logHeight]
  exact pointRefs_map_logHeight_aux lb shape 0

private theorem list_filter_map_length {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.filter (fun a => p (f a))).length = ((l.map f).filter p).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

private theorem flatMap_replicate_take_prefix (lb : Nat) (mats : List MatrixShape) (k : Nat) :
    (mats.flatMap fun m => List.replicate m.numPoints (m.logDegree + lb)).take (matPtOffPrefix mats k) =
      (mats.take k).flatMap fun m => List.replicate m.numPoints (m.logDegree + lb) := by
  induction mats generalizing k with
  | nil => simp [matPtOffPrefix]
  | cons m ms ih =>
    cases k with
    | zero => simp [matPtOffPrefix]
    | succ k =>
      simp only [matPtOffPrefix, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
      have hlen : (List.replicate m.numPoints (m.logDegree + lb)).length = m.numPoints :=
        List.length_replicate
      rw [List.take_append, hlen, List.take_of_length_le (by rw [hlen]; exact Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      rw [← matPtOffPrefix, ih]

/-- Exact connection to `Verifier.levelOpenings`: the number of openings strictly preceding
matrix `m` in `levelOpenings lb shape n j` (where `h + j = n`) equals `matOidxPrefix lb shape.flatten h m`. -/
theorem matOidxPrefix_eq_levelOpenings_prefix (lb : Nat) (shape : ClaimShape)
    (n j h m : Nat) (hh : h + j = n) :
    (((openingRefs lb shape).take (matPtOffPrefix shape.flatten m)).filter
      (fun o => o.logHeight + j == n)).length =
      matOidxPrefix lb shape.flatten h m := by
  have hfm := list_filter_map_length OpeningRef.logHeight (fun x => x + j == n)
    ((openingRefs lb shape).take (matPtOffPrefix shape.flatten m))
  rw [hfm, List.map_take, openingRefs_map_logHeight, flatMap_replicate_take_prefix]
  rw [list_filter_flatMap, list_length_flatMap]
  unfold matOidxPrefix
  congr 1
  apply List.map_congr_left
  intro ms _
  rw [filter_replicate_length]
  by_cases heq : ms.logDegree + lb = h
  · simp [heq, hh]
  · have hne : ms.logDegree + lb + j ≠ n := by omega
    simp [heq, hne]

/-! ## 2. Reusable Micro-VM Macro Emitters & Certified Hoare Triples -/

def emitSetCell (v dst : Nat) : List VmInstr :=
  [insMoviNat v] ++ emitStoreR0Abs dst

def emitCopyCell (src dst : Nat) : List VmInstr :=
  emitLoadAbs src ++ emitStoreR0Abs dst

def emitIncCell (addr : Nat) : List VmInstr :=
  emitLoadAbs addr ++ [insAddi 1] ++ emitStoreR0Abs addr

def emitLoopCmp (limAddr idxAddr exitTarget : Nat) : List VmInstr :=
  emitLoadAbs limAddr ++ [insMovFromR0 2] ++ emitLoadAbs idxAddr ++ [insBeq 2 exitTarget]

def emitLtBoolBranch (aAddr bAddr falseTarget : Nat) : List VmInstr :=
  emitLoadAbs aAddr ++ emitStoreR0Abs Ram.ARG0 ++
  emitLoadAbs bAddr ++ emitStoreR0Abs Ram.ARG1 ++
  [insJal 17823] ++ emitLoadAbs Ram.RET0 ++ emitBeqImm 0 falseTarget

def emitSubCells (aAddr bAddr dstAddr : Nat) : List VmInstr :=
  emitLoadAbs bAddr ++ [insMovFromR0 2] ++ emitLoadAbs aAddr ++ [insSubR 2] ++ emitStoreR0Abs dstAddr

def emitLoadIdxAdd (base idxAddr addAddr dstAddr : Nat) : List VmInstr :=
  emitLoadIdx base idxAddr ++ [insMovFromR0 2] ++ emitLoadAbs addAddr ++ [insAddR 2] ++
  emitStoreR0Abs dstAddr

def emitLoadIdxSub (base idxAddr aAddr dstAddr : Nat) : List VmInstr :=
  emitLoadIdx base idxAddr ++ [insMovFromR0 2] ++ emitLoadAbs aAddr ++ [insSubR 2] ++
  emitStoreR0Abs dstAddr

@[simp] theorem emitSetCell_len (v d : Nat) : (emitSetCell v d).length = 6 := by simp [emitSetCell]
@[simp] theorem emitCopyCell_len (s d : Nat) : (emitCopyCell s d).length = 8 := by simp [emitCopyCell]
@[simp] theorem emitIncCell_len (a : Nat) : (emitIncCell a).length = 9 := by simp [emitIncCell]
@[simp] theorem emitLoopCmp_len (l i e : Nat) : (emitLoopCmp l i e).length = 8 := by simp [emitLoopCmp]
@[simp] theorem emitLtBoolBranch_len (a b f : Nat) : (emitLtBoolBranch a b f).length = 24 := by
  simp [emitLtBoolBranch]
@[simp] theorem emitSubCells_len (a b d : Nat) : (emitSubCells a b d).length = 13 := by
  simp [emitSubCells]
@[simp] theorem emitLoadIdxAdd_len (b i a d : Nat) : (emitLoadIdxAdd b i a d).length = 16 := by
  simp [emitLoadIdxAdd, emitLoadIdx]
@[simp] theorem emitLoadIdxSub_len (b i a d : Nat) : (emitLoadIdxSub b i a d).length = 16 := by
  simp [emitLoadIdxSub, emitLoadIdx]

section MacroProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

theorem exec_setCell {pc v dst : Nat} (hord : dst < Goldilocks.order)
    (hc : CodeAt prog pc (emitSetCell v dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 6) (fun _ => True)
      (fun s u => u.mem = memWrite s.mem dst (cell v) ∧ u.r0 = Goldilocks.ofNat v) := by
  obtain ⟨c1, c2⟩ := codeAt_split hc (n := 1) rfl
  intro fuel s hp _ run
  obtain ⟨f1, s1, hf1, hs1, p1, e1, r1⟩ := exec_moviNat v (codeAt_head c1) fuel s hp trivial run
  obtain ⟨f2, s2, hf2, hs2, p2, e2, r2⟩ := exec_emitStoreR0Abs hord c2 f1 s1 p1 trivial r1
  refine ⟨f2, s2, by omega, by omega, by omega, ?_, r2⟩
  rw [e2, e1]; exact ⟨rfl, rfl⟩

theorem exec_copyCell {pc src dst : Nat}
    (hsOrd : src < Goldilocks.order) (hdOrd : dst < Goldilocks.order)
    (hc : CodeAt prog pc (emitCopyCell src dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 8) (fun _ => True)
      (fun s u => u.mem = memWrite s.mem dst (GoldilocksExt5.embed (s.mem src).c0)) := by
  obtain ⟨c1, c2⟩ := codeAt_split hc (n := 3) rfl
  intro fuel s hp _ run
  obtain ⟨f1, s1, hf1, hs1, p1, e1, r1⟩ := exec_emitLoadAbs hsOrd c1 fuel s hp trivial run
  obtain ⟨f2, s2, hf2, hs2, p2, e2, r2⟩ := exec_emitStoreR0Abs hdOrd c2 f1 s1 p1 trivial r1
  exact ⟨f2, s2, by omega, by omega, by omega, by rw [e2, e1], r2⟩

theorem exec_incCell {pc addr n : Nat} (hord : addr < Goldilocks.order)
    (hc : CodeAt prog pc (emitIncCell addr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 9)
      (fun s => s.mem addr = cell n)
      (fun s u => u.mem = memWrite s.mem addr (cell (n + 1))) := by
  have hsp : emitIncCell addr = emitLoadAbs addr ++ ([insAddi 1] ++ emitStoreR0Abs addr) := by
    simp [emitIncCell, List.append_assoc]
  rw [hsp] at hc
  obtain ⟨c1, c23⟩ := codeAt_split hc (n := 3) rfl
  obtain ⟨c2, c3⟩ := codeAt_split c23 (n := 1) rfl
  intro fuel s hp hmem run
  obtain ⟨f1, s1, hf1, hs1, p1, e1, r1⟩ := exec_emitLoadAbs hord c1 fuel s hp trivial run
  obtain ⟨f2, s2, hf2, hs2, p2, e2, r2⟩ := exec_addi 1 (codeAt_head c2) f1 s1 p1 trivial r1
  obtain ⟨f3, s3, hf3, hs3, p3, e3, r3⟩ := exec_emitStoreR0Abs hord c3 f2 s2 p2 trivial r2
  refine ⟨f3, s3, by omega, by omega, by omega, ?_, r3⟩
  rw [e3, e2, e1]; dsimp only; rw [hmem]
  simp only [cell, GoldilocksExt5.embed, gl_add_ofNat_eq]

theorem exec_loopCmp {pc limAddr idxAddr exitTarget lim idx : Nat}
    (hlOrd : limAddr < Goldilocks.order) (hiOrd : idxAddr < Goldilocks.order)
    (htOrd : exitTarget < Goldilocks.order)
    (hlim : lim < Goldilocks.order) (hidx : idx < Goldilocks.order)
    (hc : CodeAt prog pc (emitLoopCmp limAddr idxAddr exitTarget)) :
    ExecLeadsP prog pubIo memSize tape pc (if idx = lim then exitTarget else pc + 8)
      (fun s => s.mem limAddr = cell lim ∧ s.mem idxAddr = cell idx)
      (fun s u => u.mem = s.mem) := by
  have hsp : emitLoopCmp limAddr idxAddr exitTarget =
      emitLoadAbs limAddr ++ ([insMovFromR0 2] ++ (emitLoadAbs idxAddr ++ [insBeq 2 exitTarget])) := by
    simp [emitLoopCmp, List.append_assoc]
  rw [hsp] at hc
  obtain ⟨c1, r1⟩ := codeAt_split hc (n := 3) rfl
  obtain ⟨c2, r2⟩ := codeAt_split r1 (n := 1) rfl
  obtain ⟨c3, c4⟩ := codeAt_split r2 (n := 3) rfl
  intro fuel s hp ⟨hL, hI⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, e1, run1⟩ := exec_emitLoadAbs hlOrd c1 fuel s hp trivial run
  obtain ⟨f2, s2, hf2, hs2, p2, e2, run2⟩ := exec_movFromR0 2 (by decide) (codeAt_head c2) f1 s1 p1 trivial run1
  obtain ⟨f3, s3, hf3, hs3, p3, e3, run3⟩ := exec_emitLoadAbs hiOrd c3 f2 s2 p2 trivial run2
  have hs3 : s3.r0 = Goldilocks.ofNat idx ∧ s3.getReg 2 = Goldilocks.ofNat lim ∧ s3.mem = s.mem := by
    rw [e3, e2, e1]; simp [VmState.setReg, VmState.getReg, hL, hI, cell, GoldilocksExt5.embed]
  obtain ⟨f4, s4, hf4, hs4, run4, br⟩ := exec_beq_split (rs := 2) (by decide) htOrd (codeAt_head c4) p3 run3
  rcases br with ⟨heq, e4⟩ | ⟨hne, e4⟩
  · rw [hs3.1, hs3.2.1] at heq
    have heqN : idx = lim := gl_ofNat_inj_of_lt hidx hlim heq
    rw [ite_eq_left heqN]
    exact ⟨f4, s4, by omega, by omega, by rw [e4], by rw [e4, hs3.2.2], run4⟩
  · rw [hs3.1, hs3.2.1] at hne
    have hneN : idx ≠ lim := fun h => hne (by rw [h])
    rw [ite_eq_right hneN]
    exact ⟨f4, s4, by omega, by omega, by rw [e4], by rw [e4, hs3.2.2], run4⟩

theorem exec_ltBoolBranch {pc aAddr bAddr falseTarget a b : Nat}
    (haOrd : aAddr < Goldilocks.order) (hbOrd : bAddr < Goldilocks.order)
    (hbNeArg0 : bAddr ≠ Ram.ARG0) (hfOrd : falseTarget < Goldilocks.order)
    (hretOrd : pc + 17 < Goldilocks.order)
    (ha32 : a < 2 ^ 32) (hb32 : b < 2 ^ 32)
    (cSub : CodeAt prog 17823 (emitSubH3U32LtBool 17823))
    (hc : CodeAt prog pc (emitLtBoolBranch aAddr bAddr falseTarget)) :
    ExecLeadsP prog pubIo memSize tape pc (if a < b then pc + 24 else falseTarget)
      (fun s => s.mem aAddr = cell a ∧ s.mem bAddr = cell b)
      (fun s u =>
        MemAgreeOn (fun x => x ≠ Ram.ARG0 ∧ x ≠ Ram.ARG1 ∧ x ≠ Ram.RET0) s.mem u.mem) := by
  have hsp : emitLtBoolBranch aAddr bAddr falseTarget =
      emitCopyCell aAddr Ram.ARG0 ++
      (emitCopyCell bAddr Ram.ARG1 ++
       ([insJal 17823] ++ (emitLoadAbs Ram.RET0 ++ emitBeqImm 0 falseTarget))) := by
    simp [emitLtBoolBranch, emitCopyCell, List.append_assoc]
  rw [hsp] at hc
  obtain ⟨c1, r1⟩ := codeAt_split hc (n := 8) rfl
  obtain ⟨c2, r2⟩ := codeAt_split r1 (n := 8) rfl
  obtain ⟨c3, r3⟩ := codeAt_split r2 (n := 1) rfl
  obtain ⟨c4, c5⟩ := codeAt_split r3 (n := 3) rfl
  intro fuel s hp ⟨hA, hB⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, m1, run1⟩ := exec_copyCell haOrd (by decide) c1 fuel s hp trivial run
  obtain ⟨f2, s2, hf2, hs2, p2, m2, run2⟩ := exec_copyCell hbOrd (by decide) c2 f1 s1 p1 trivial run1
  obtain ⟨f3, s3, hf3, hs3, p3, e3, run3⟩ := exec_jal (target := 17823) (by decide) (codeAt_head c3) f2 s2 p2 trivial run2
  have hA3 : s3.mem Ram.ARG0 = cell a := by
    rw [e3, m2, memWrite_ne (by decide), m1, memWrite_same, hA]; rfl
  have hB3 : s3.mem Ram.ARG1 = cell b := by
    rw [e3, m2, memWrite_same, m1, memWrite_ne hbNeArg0, hB]; rfl
  have haNat : (s3.mem Ram.ARG0).c0.toNat = a := by
    rw [hA3]; exact gl_toNat_ofNat_of_lt (Nat.lt_trans ha32 gl_two32_lt_order)
  have hbNat : (s3.mem Ram.ARG1).c0.toNat = b := by
    rw [hB3]; exact gl_toNat_ofNat_of_lt (Nat.lt_trans hb32 gl_two32_lt_order)
  obtain ⟨f4, s4, hf4, hs4, p4, ⟨m4, _⟩, run4⟩ :=
    exec_subH3U32LtBool (pc := 17823) (retPc := pc + 17) hretOrd (by decide) cSub f3 s3 p3
      ⟨by rw [e3], by rw [haNat]; exact ha32, by rw [hbNat]; exact hb32⟩ run3
  obtain ⟨f5, s5, hf5, hs5, p5, e5, run5⟩ :=
    exec_emitLoadAbs (by decide) c4 f4 s4 (by omega) trivial run4
  have hRet5 : s5.r0 = Goldilocks.ofNat (if a < b then 1 else 0) := by
    rw [e5, m4, memWrite_same, haNat, hbNat]; rfl
  obtain ⟨f6, s6, hf6, hs6, run6, br⟩ := exec_emitBeqImm_split hfOrd c5 p5 run5
  have hFr : ∀ x, x ≠ Ram.ARG0 ∧ x ≠ Ram.ARG1 ∧ x ≠ Ram.RET0 → s5.mem x = s.mem x := fun x ⟨h0, h1, h2⟩ => by
    rw [e5, m4, memWrite_ne h2, e3, m2, memWrite_ne h1, m1, memWrite_ne h0]
  by_cases hlt : a < b
  · rw [ite_eq_left hlt] at hRet5 ⊢
    rcases br with ⟨heq, _⟩ | ⟨_, e6⟩
    · rw [hRet5] at heq; exact absurd (gl_ofNat_inj_of_lt (by decide) (by decide) heq) (by decide)
    · refine ⟨f6, s6, by omega, by omega, by rw [e6], fun x hx => ?_, run6⟩
      rw [e6]; exact hFr x hx
  · rw [ite_eq_right hlt] at hRet5 ⊢
    rcases br with ⟨_, e6⟩ | ⟨hne, _⟩
    · refine ⟨f6, s6, by omega, by omega, by rw [e6], fun x hx => ?_, run6⟩
      rw [e6]; exact hFr x hx
    · exact absurd hRet5 hne

theorem exec_subCells {pc aAddr bAddr dstAddr a b : Nat}
    (haOrd : aAddr < Goldilocks.order) (hbOrd : bAddr < Goldilocks.order) (hdOrd : dstAddr < Goldilocks.order)
    (hle : b ≤ a) (ha : a < Goldilocks.order)
    (hc : CodeAt prog pc (emitSubCells aAddr bAddr dstAddr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 13)
      (fun s => s.mem aAddr = cell a ∧ s.mem bAddr = cell b)
      (fun s u => u.mem = memWrite s.mem dstAddr (cell (a - b))) := by
  have hsp : emitSubCells aAddr bAddr dstAddr =
      emitLoadAbs bAddr ++ ([insMovFromR0 2] ++ (emitLoadAbs aAddr ++ ([insSubR 2] ++ emitStoreR0Abs dstAddr))) := by
    simp [emitSubCells, List.append_assoc]
  rw [hsp] at hc
  obtain ⟨c1, r1⟩ := codeAt_split hc (n := 3) rfl
  obtain ⟨c2, r2⟩ := codeAt_split r1 (n := 1) rfl
  obtain ⟨c3, r3⟩ := codeAt_split r2 (n := 3) rfl
  obtain ⟨c4, c5⟩ := codeAt_split r3 (n := 1) rfl
  intro fuel s hp ⟨hA, hB⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, e1, run1⟩ := exec_emitLoadAbs hbOrd c1 fuel s hp trivial run
  obtain ⟨f2, s2, hf2, hs2, p2, e2, run2⟩ := exec_movFromR0 2 (by decide) (codeAt_head c2) f1 s1 p1 trivial run1
  obtain ⟨f3, s3, hf3, hs3, p3, e3, run3⟩ := exec_emitLoadAbs haOrd c3 f2 s2 p2 trivial run2
  obtain ⟨f4, s4, hf4, hs4, p4, e4, run4⟩ := exec_subR 2 (by decide) (codeAt_head c4) f3 s3 p3 trivial run3
  obtain ⟨f5, s5, hf5, hs5, p5, e5, run5⟩ := exec_emitStoreR0Abs hdOrd c5 f4 s4 p4 trivial run4
  have hsub : (Goldilocks.ofNat a).sub (Goldilocks.ofNat b) = Goldilocks.ofNat (a - b) := by
    apply gl_eq_of_toNat_eq
    rw [gl_sub_toNat_of_le, gl_toNat_ofNat_of_lt ha, gl_toNat_ofNat_of_lt (by omega),
      gl_toNat_ofNat_of_lt (by omega)]
    rw [gl_toNat_ofNat_of_lt ha, gl_toNat_ofNat_of_lt (by omega)]; exact hle
  refine ⟨f5, s5, by omega, by omega, by omega, ?_, run5⟩
  rw [e5, e4, e3, e2, e1]; simp [VmState.setReg, VmState.getReg, hA, hB, cell, GoldilocksExt5.embed, hsub]

theorem exec_loadIdxAdd {pc base idxAddr addAddr dstAddr idx v addVal : Nat}
    (hiOrd : idxAddr < Goldilocks.order) (haOrd : addAddr < Goldilocks.order) (hdOrd : dstAddr < Goldilocks.order)
    (hIdxOrd : idx + base < Goldilocks.order)
    (hc : CodeAt prog pc (emitLoadIdxAdd base idxAddr addAddr dstAddr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 16)
      (fun s => s.mem idxAddr = cell idx ∧ s.mem (idx + base) = cell v ∧ s.mem addAddr = cell addVal)
      (fun s u => u.mem = memWrite s.mem dstAddr (cell (addVal + v))) := by
  have hsp : emitLoadIdxAdd base idxAddr addAddr dstAddr =
      emitLoadIdx base idxAddr ++ ([insMovFromR0 2] ++ (emitLoadAbs addAddr ++ ([insAddR 2] ++ emitStoreR0Abs dstAddr))) := by
    simp [emitLoadIdxAdd, List.append_assoc]
  rw [hsp] at hc
  obtain ⟨c1, r1⟩ := codeAt_split hc (n := 6) rfl
  obtain ⟨c2, r2⟩ := codeAt_split r1 (n := 1) rfl
  obtain ⟨c3, r3⟩ := codeAt_split r2 (n := 3) rfl
  obtain ⟨c4, c5⟩ := codeAt_split r3 (n := 1) rfl
  intro fuel s hp ⟨hI, hV, hA⟩ run
  have hIdxNat : (s.mem idxAddr).c0.toNat = idx := by
    rw [hI]; exact gl_toNat_ofNat_of_lt (by omega)
  obtain ⟨f1, s1, hf1, hs1, p1, ⟨_, _, v1, m1, _, _⟩, run1⟩ :=
    exec_emitLoadIdx hiOrd c1 fuel s hp (by dsimp only; rw [hIdxNat]; exact hIdxOrd) run
  obtain ⟨f2, s2, hf2, hs2, p2, e2, run2⟩ := exec_movFromR0 2 (by decide) (codeAt_head c2) f1 s1 p1 trivial run1
  obtain ⟨f3, s3, hf3, hs3, p3, e3, run3⟩ := exec_emitLoadAbs haOrd c3 f2 s2 p2 trivial run2
  obtain ⟨f4, s4, hf4, hs4, p4, e4, run4⟩ := exec_addR 2 (by decide) (codeAt_head c4) f3 s3 p3 trivial run3
  obtain ⟨f5, s5, hf5, hs5, p5, e5, run5⟩ := exec_emitStoreR0Abs hdOrd c5 f4 s4 p4 trivial run4
  refine ⟨f5, s5, by omega, by omega, by omega, ?_, run5⟩
  rw [e5, e4, e3, e2]
  simp only [VmState.setReg, VmState.getReg, m1, hA, v1, hIdxNat, hV, cell, GoldilocksExt5.embed, gl_add_ofNat_eq]

theorem exec_loadIdxSub {pc base idxAddr aAddr dstAddr idx v aVal : Nat}
    (hiOrd : idxAddr < Goldilocks.order) (haOrd : aAddr < Goldilocks.order) (hdOrd : dstAddr < Goldilocks.order)
    (hIdxOrd : idx + base < Goldilocks.order) (hle : v ≤ aVal) (haLt : aVal < Goldilocks.order)
    (hc : CodeAt prog pc (emitLoadIdxSub base idxAddr aAddr dstAddr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 16)
      (fun s => s.mem idxAddr = cell idx ∧ s.mem (idx + base) = cell v ∧ s.mem aAddr = cell aVal)
      (fun s u => u.mem = memWrite s.mem dstAddr (cell (aVal - v))) := by
  have hsp : emitLoadIdxSub base idxAddr aAddr dstAddr =
      emitLoadIdx base idxAddr ++ ([insMovFromR0 2] ++ (emitLoadAbs aAddr ++ ([insSubR 2] ++ emitStoreR0Abs dstAddr))) := by
    simp [emitLoadIdxSub, List.append_assoc]
  rw [hsp] at hc
  obtain ⟨c1, r1⟩ := codeAt_split hc (n := 6) rfl
  obtain ⟨c2, r2⟩ := codeAt_split r1 (n := 1) rfl
  obtain ⟨c3, r3⟩ := codeAt_split r2 (n := 3) rfl
  obtain ⟨c4, c5⟩ := codeAt_split r3 (n := 1) rfl
  intro fuel s hp ⟨hI, hV, hA⟩ run
  have hIdxNat : (s.mem idxAddr).c0.toNat = idx := by
    rw [hI]; exact gl_toNat_ofNat_of_lt (by omega)
  obtain ⟨f1, s1, hf1, hs1, p1, ⟨_, _, v1, m1, _, _⟩, run1⟩ :=
    exec_emitLoadIdx hiOrd c1 fuel s hp (by dsimp only; rw [hIdxNat]; exact hIdxOrd) run
  obtain ⟨f2, s2, hf2, hs2, p2, e2, run2⟩ := exec_movFromR0 2 (by decide) (codeAt_head c2) f1 s1 p1 trivial run1
  obtain ⟨f3, s3, hf3, hs3, p3, e3, run3⟩ := exec_emitLoadAbs haOrd c3 f2 s2 p2 trivial run2
  obtain ⟨f4, s4, hf4, hs4, p4, e4, run4⟩ := exec_subR 2 (by decide) (codeAt_head c4) f3 s3 p3 trivial run3
  obtain ⟨f5, s5, hf5, hs5, p5, e5, run5⟩ := exec_emitStoreR0Abs hdOrd c5 f4 s4 p4 trivial run4
  have hsub : (Goldilocks.ofNat aVal).sub (Goldilocks.ofNat v) = Goldilocks.ofNat (aVal - v) := by
    apply gl_eq_of_toNat_eq
    rw [gl_sub_toNat_of_le, gl_toNat_ofNat_of_lt haLt, gl_toNat_ofNat_of_lt (by omega),
      gl_toNat_ofNat_of_lt (by omega)]
    rw [gl_toNat_ofNat_of_lt haLt, gl_toNat_ofNat_of_lt (by omega)]; exact hle
  refine ⟨f5, s5, by omega, by omega, by omega, ?_, run5⟩
  rw [e5, e4, e3, e2]
  simp only [VmState.setReg, VmState.getReg, m1, hA, v1, hIdxNat, hV, cell, GoldilocksExt5.embed, hsub]

end MacroProofs

/-! ## 3. Exact Production ROM Code Blocks (`12728..13512`) -/

/-- `12728..12734` (`p4_cok_done`, `6` instrs): initializes `t[9] := 0`. -/
def initHzCode : List VmInstr := emitSetCell 0 (t 9)

/-- `12734..12769` (`p4_hz_loop`, `35` instrs): zeros `H_HIST[0..=32]`. -/
def hzLoopCode : List VmInstr :=
  emitLoadAbs (t 9) ++ emitBeqImm 33 12769 ++
  emitSetCell 0 (t 10) ++
  emitStoreR0IdxFrom Hop3ProdRam.hHist (t 9) (t 10) ++
  emitIncCell (t 9) ++ [insJmp 12734]

/-- `12769..12780` (`p4_hz_done`, `11` instrs): initializes `t[7] := 0`, `t[9] := 0`. -/
def hzDoneCode : List VmInstr :=
  emitSetCell 0 (t 7) ++ emitStoreR0Abs (t 9)

/-- `12780..12891` (`p4_mscan`, `111` instrs): scans matrices for `max_w` and `H_HIST`. -/
def mscanCode : List VmInstr :=
  emitLoopCmp (t 3) (t 9) 12891 ++
  emitLoadIdx Hop3ProdRam.matW (t 9) ++ emitStoreR0Abs (t 10) ++
  emitLtBoolBranch (t 7) (t 10) 12831 ++
  emitCopyCell (t 10) (t 7) ++
  -- `12831 p4_ms_wkeep`:
  emitLoadIdx Hop3ProdRam.matLh (t 9) ++ emitStoreR0Abs (t 10) ++
  emitLoadIdx Hop3ProdRam.matNpts (t 9) ++ emitStoreR0Abs (t 11) ++
  emitLoadIdxAdd Hop3ProdRam.hHist (t 10) (t 11) (t 11) ++
  emitStoreR0IdxFrom Hop3ProdRam.hHist (t 10) (t 11) ++
  emitIncCell (t 9) ++ [insJmp 12780]

/-- `12891..12908` (`p4_mscan_done`, `17` instrs): sets `t[8] := 0`, `t[9] := 0`, `t[10] := 33`. -/
def mscanDoneCode : List VmInstr :=
  emitSetCell 0 (t 8) ++ emitStoreR0Abs (t 9) ++ emitSetCell 33 (t 10)

/-- `12908..12990` (`p4_dh_loop`, `82` instrs): builds descending `DIST_H` and `max_open`. -/
def dhLoopCode : List VmInstr :=
  emitLoadAbs (t 10) ++ emitBeqImm 0 12990 ++
  [insSubi 1] ++ emitStoreR0Abs (t 10) ++
  emitLoadIdx Hop3ProdRam.hHist (t 10) ++ emitBeqImm 0 12908 ++
  emitStoreR0Abs (t 11) ++
  emitLtBoolBranch (t 8) (t 11) 12968 ++
  emitCopyCell (t 11) (t 8) ++
  -- `12968 p4_dh_keep`:
  emitStoreR0IdxFrom Hop3ProdRam.distH (t 9) (t 10) ++
  emitIncCell (t 9) ++ [insJmp 12908]

/-- `12990..13116` (`p4_dh_done`, `126` instrs): asserts caps/heights and initializes schedule loop. -/
def dhDoneCode : List VmInstr :=
  emitLoadAbs (t 9) ++ emitBeqImm 0 24868 ++
  emitAssertLeImm 20926 (t 7) Hop3ProdRam.maxWidth ++
  emitAssertLeImm 20926 (t 8) Hop3ProdRam.maxOpen ++
  emitCopyCell Hop3ProdRam.distH (t 5) ++
  emitAssertLeAddr 20926 Hop3ProdRam.pLogFinH (t 5) ++
  emitLoadAbs (t 9) ++ [insSubi 1] ++ emitStoreR0Abs (t 10) ++
  emitLoadIdx Hop3ProdRam.distH (t 10) ++ emitStoreR0Abs (t 10) ++
  emitAssertLeAddr 20926 Hop3ProdRam.pLogFinH (t 10) ++
  emitSetCell 0 (t 6) ++ emitStoreR0Abs Hop3ProdRam.friCum ++
  emitCopyCell (t 5) (t 10) ++
  emitSetCell 1 (t 11)

/-- `13116..13379` (`p4_fs_loop`, `263` instrs): computes `FRI_ARITIES` and `FRI_CUM`. -/
def fsLoopCode : List VmInstr :=
  emitLtBoolBranch Hop3ProdRam.pLogFinH (t 10) 13379 ++
  emitAssertLtImm 20926 (t 6) Hop3ProdRam.maxFriRounds ++
  emitSubCells (t 10) Hop3ProdRam.pLogFinH (t 12) ++
  emitLtBoolBranch Hop3ProdRam.pMla (t 12) 13200 ++
  emitCopyCell Hop3ProdRam.pMla (t 12) ++
  -- `13200 p4_fs_chk_pend`:
  emitLtBoolBranch (t 11) (t 9) 13272 ++
  emitLoadIdxSub Hop3ProdRam.distH (t 11) (t 10) (t 13) ++
  emitLtBoolBranch (t 13) (t 12) 13272 ++
  emitCopyCell (t 13) (t 12) ++
  -- `13272 p4_fs_step`:
  emitStoreR0IdxFrom Hop3ProdRam.friArities (t 6) (t 12) ++
  emitSubCells (t 10) (t 12) (t 10) ++
  emitLoadIdxAdd Hop3ProdRam.friCum (t 6) (t 12) (t 13) ++
  emitIncCell (t 6) ++
  emitStoreR0IdxFrom Hop3ProdRam.friCum (t 6) (t 13) ++
  emitLtBoolBranch (t 11) (t 9) 13116 ++
  emitLoadIdx Hop3ProdRam.distH (t 11) ++ [insMovFromR0 2] ++ emitLoadAbs (t 10) ++ [insBne 2 13116] ++
  emitIncCell (t 11) ++ [insJmp 13116]

/-- `13379..13385` (`p4_fs_done`, `6` instrs): initializes `t[9] := 0`. -/
def fsDoneCode : List VmInstr := emitSetCell 0 (t 9)

/-- `13385..13500` (`p4_hor_loop` + `p4_oidx_loop`, `115` instrs): builds `H_TO_R` and `MAT_OIDX_START`. -/
def horLoopCode : List VmInstr :=
  emitLoadAbs (t 6) ++ [insAddi 1, insMovFromR0 2] ++ emitLoadAbs (t 9) ++ [insBeq 2 13500] ++
  emitLoadIdxSub Hop3ProdRam.friCum (t 9) (t 5) (t 10) ++
  emitStoreR0IdxFrom Hop3ProdRam.hToR (t 10) (t 9) ++
  emitSetCell 0 (t 11) ++ emitStoreR0Abs (t 12) ++
  -- `13433 p4_oidx_loop`:
  emitLoopCmp (t 3) (t 12) 13490 ++
  emitLoadIdx Hop3ProdRam.matLh (t 12) ++ [insMovFromR0 2] ++ emitLoadAbs (t 10) ++ [insBne 2 13480] ++
  emitStoreR0IdxFrom Hop3ProdRam.matOidxStart (t 12) (t 11) ++
  emitLoadIdxAdd Hop3ProdRam.matNpts (t 12) (t 11) (t 11) ++
  -- `13480 p4_oidx_nxt`:
  emitIncCell (t 12) ++ [insJmp 13433] ++
  -- `13490 p4_oidx_done`:
  emitIncCell (t 9) ++ [insJmp 13385]

/-- `13500..13512` (`p4_hor_done`, `12` instrs): sets `t[9] := 0`, `t[10] := 1` for `p4_twk_col`. -/
def horDoneCode : List VmInstr :=
  emitSetCell 0 (t 9) ++ emitSetCell 1 (t 10)

/-- Full Phase 4 FRI schedule section (`12734..13512`, `778` instrs). -/
def code : List VmInstr :=
  hzLoopCode ++ hzDoneCode ++ mscanCode ++ mscanDoneCode ++ dhLoopCode ++
  dhDoneCode ++ fsLoopCode ++ fsDoneCode ++ horLoopCode ++ horDoneCode

/-- Full Phase 4 FRI schedule section including `p4_cok_done` (`12728..13512`, `784` instrs). -/
def codeFromCokDone : List VmInstr := initHzCode ++ code

theorem code_lengths :
    initHzCode.length = 6 ∧ hzLoopCode.length = 35 ∧ hzDoneCode.length = 11 ∧
    mscanCode.length = 111 ∧ mscanDoneCode.length = 17 ∧ dhLoopCode.length = 82 ∧
    dhDoneCode.length = 126 ∧ fsLoopCode.length = 263 ∧ fsDoneCode.length = 6 ∧
    horLoopCode.length = 115 ∧ horDoneCode.length = 12 ∧
    code.length = 778 ∧ codeFromCokDone.length = 784 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [initHzCode, hzLoopCode, hzDoneCode, mscanCode, mscanDoneCode, dhLoopCode,
      dhDoneCode, fsLoopCode, fsDoneCode, horLoopCode, horDoneCode, code, codeFromCokDone,
      List.length_append, List.length_cons, List.length_nil,
      emitSetCell_len, emitCopyCell_len, emitIncCell_len, emitLoopCmp_len, emitLtBoolBranch_len,
      emitSubCells_len, emitLoadIdxAdd_len, emitLoadIdxSub_len,
      emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len, emitAssertLeImm_length,
      emitAssertLeAddr_length, emitAssertLtImm_length, emitLoadIdx, emitStoreR0IdxFrom]

/-! ## 4. RAM Invariants & Framing Predicate -/

/-- Exact Phase 4 matrix-shape RAM invariant entering `p4_hz_loop` (`12734`) / `p4_cok_done` (`12728`). -/
structure FriShapeRamInv (mem : Mem) (fri : FriParams) (shape : ClaimShape) : Prop where
  matsCap : shape.flatten.length ≤ Hop3ProdRam.maxMats
  ptsCap : (pointRefs fri.logBlowup shape).length < 2 ^ 32
  memTotalMats : mem (t 3) = cell shape.flatten.length
  matsOk : ∀ (m : Nat) (hm : m < shape.flatten.length),
    let ms := shape.flatten[m]
    ms.logDegree + fri.logBlowup ≤ 32 ∧
    ms.width < 2 ^ 32 ∧
    1 ≤ ms.numPoints ∧ ms.numPoints < 2 ^ 32 ∧
    mem (Hop3ProdRam.matLh + m) = cell (ms.logDegree + fri.logBlowup) ∧
    mem (Hop3ProdRam.matW + m) = cell ms.width ∧
    mem (Hop3ProdRam.matNpts + m) = cell ms.numPoints

/-- Exact Phase 4 FRI schedule RAM invariant at `p4_twk_col` (`13512`). -/
structure FriScheduleRamInv (mem : Mem) (fri : FriParams) (shape : ClaimShape) : Prop where
  nonempty : shape.flatten ≠ []
  heightsGeFinal : ∀ m ∈ shape.flatten, fri.logFinalHeight ≤ m.logDegree + fri.logBlowup
  maxWidthCap : maxWidth shape ≤ Hop3ProdRam.maxWidth
  maxOpenCap : maxOpeningsPerHeight fri.logBlowup shape ≤ Hop3ProdRam.maxOpen
  roundsCap : (scheduleOfShape fri shape).length ≤ Hop3ProdRam.maxFriRounds
  valid : scheduleValid fri shape (scheduleOfShape fri shape) = true
  memLogMaxH : mem (t 5) = cell (logMaxHeight fri.logBlowup shape)
  memRounds : mem (t 6) = cell (scheduleOfShape fri shape).length
  memMaxW : mem (t 7) = cell (maxWidth shape)
  memMaxOpen : mem (t 8) = cell (maxOpeningsPerHeight fri.logBlowup shape)
  memArities : ∀ (i : Nat) (hi : i < (scheduleOfShape fri shape).length),
    mem (Hop3ProdRam.friArities + i) = cell (scheduleOfShape fri shape)[i]
  memCum : ∀ i ≤ (scheduleOfShape fri shape).length,
    mem (Hop3ProdRam.friCum + i) = cell (cumLogArity (scheduleOfShape fri shape) i)
  memHToR : ∀ r ≤ (scheduleOfShape fri shape).length,
    mem (Hop3ProdRam.hToR + (logMaxHeight fri.logBlowup shape -
      cumLogArity (scheduleOfShape fri shape) r)) = cell r
  memMatOidxStart : ∀ (m : Nat) (hm : m < shape.flatten.length),
    mem (Hop3ProdRam.matOidxStart + m) =
      cell (matOidxPrefix fri.logBlowup shape.flatten (shape.flatten[m].logDegree + fri.logBlowup) m)
  memTwkK : mem (t 9) = cell 0
  memTwkP : mem (t 10) = cell 1

/-- Exact framing predicate: every RAM cell outside the FRI schedule scratch/output slots
is untouched across `12728..13512` (preserving `SP`, call stack, `B2_NEXT_H`, `CONST_ONE`,
challenger `46..99`, static tables, FRI params, `t[0..4]`, `matK..matClOff`, `matPts`, `claimedVals`,
and all addresses `≥ 21513`). -/
def frame (a : Nat) : Prop :=
  a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
  ¬ (Hop3ProdRam.hHist ≤ a ∧ a < Hop3ProdRam.hHist + 33) ∧
  ¬ (Hop3ProdRam.distH ≤ a ∧ a < Hop3ProdRam.distH + 33) ∧
  ¬ (Hop3ProdRam.hToR ≤ a ∧ a < Hop3ProdRam.hToR + 33) ∧
  ¬ (t 5 ≤ a ∧ a < t 14) ∧
  ¬ (Hop3ProdRam.matOidxStart ≤ a ∧ a < Hop3ProdRam.matOidxStart + Hop3ProdRam.maxMats) ∧
  ¬ (Hop3ProdRam.friArities ≤ a ∧ a < Hop3ProdRam.friArities + Hop3ProdRam.maxFriRounds) ∧
  ¬ (Hop3ProdRam.friCum ≤ a ∧ a < Hop3ProdRam.friCum + Hop3ProdRam.maxFriRounds + 1)

theorem frame_congr_fri {m0 m1 : Mem} {fri : FriParams}
    (hfr : MemAgreeOn frame m0 m1) (hf : Hop3FriRamInv m0 fri) : Hop3FriRamInv m1 fri := by
  have hk : ∀ a, Hop3ProdRam.pLb ≤ a → a ≤ Hop3ProdRam.pFinPolyLen → m1 a = m0 a := fun a h1 h2 =>
    hfr a (by
      unfold frame Ram.ARG0 Ram.ARG1 Ram.RET0 Hop3ProdRam.hHist Hop3ProdRam.distH Hop3ProdRam.hToR
        t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart Hop3ProdRam.maxMats
        Hop3ProdRam.friArities Hop3ProdRam.friCum Hop3ProdRam.maxFriRounds
        Hop3ProdRam.pLb Hop3ProdRam.pFinPolyLen at *; omega)
  refine ⟨(hk _ (by decide) (by decide)).trans hf.1,
    (hk _ (by decide) (by decide)).trans hf.2.1,
    (hk _ (by decide) (by decide)).trans hf.2.2.1,
    (hk _ (by decide) (by decide)).trans hf.2.2.2.1,
    (hk _ (by decide) (by decide)).trans hf.2.2.2.2.1,
    (hk _ (by decide) (by decide)).trans hf.2.2.2.2.2.1,
    (hk _ (by decide) (by decide)).trans hf.2.2.2.2.2.2.1,
    (hk _ (by decide) (by decide)).trans hf.2.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.2⟩

theorem frame_congr_shape {m0 m1 : Mem} {fri : FriParams} {shape : ClaimShape}
    (hfr : MemAgreeOn frame m0 m1) (hs : FriShapeRamInv m0 fri shape) :
    FriShapeRamInv m1 fri shape := by
  have ht3 : m1 (t 3) = m0 (t 3) := hfr _ (by unfold frame t Hop3ProdRam.t; decide)
  have hmat : ∀ a, Hop3ProdRam.matLh ≤ a → a < Hop3ProdRam.matClOff → m1 a = m0 a := fun a h1 h2 =>
    hfr a (by
      unfold frame Ram.ARG0 Ram.ARG1 Ram.RET0 Hop3ProdRam.hHist Hop3ProdRam.distH Hop3ProdRam.hToR
        t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart Hop3ProdRam.maxMats
        Hop3ProdRam.friArities Hop3ProdRam.friCum Hop3ProdRam.maxFriRounds
        Hop3ProdRam.matLh Hop3ProdRam.matClOff at *; omega)
  refine ⟨hs.matsCap, hs.ptsCap, ht3.trans hs.memTotalMats, fun m hm => ?_⟩
  have hcap := hs.matsCap
  have hm0 := hs.matsOk m hm
  refine ⟨hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1,
    (hmat _ (by unfold Hop3ProdRam.matLh; omega)
      (by unfold Hop3ProdRam.matLh Hop3ProdRam.matClOff Hop3ProdRam.maxMats at *; omega)).trans hm0.2.2.2.2.1,
    (hmat _ (by unfold Hop3ProdRam.matLh Hop3ProdRam.matW; omega)
      (by unfold Hop3ProdRam.matW Hop3ProdRam.matClOff Hop3ProdRam.maxMats at *; omega)).trans hm0.2.2.2.2.2.1,
    (hmat _ (by unfold Hop3ProdRam.matLh Hop3ProdRam.matNpts; omega)
      (by unfold Hop3ProdRam.matNpts Hop3ProdRam.matClOff Hop3ProdRam.maxMats at *; omega)).trans hm0.2.2.2.2.2.2⟩

/-- Checked code bundle for Phase 4 FRI schedule (`12728..13512` + leaf subroutines). -/
structure Checked (prog : Array VmInstr) : Prop where
  failTrap : FailTrap prog 24868
  cAssertLt : CodeAt prog 20926 (emitSubAssertU32Lt 24868)
  cLtBool : CodeAt prog 17823 (emitSubH3U32LtBool 17823)
  cInitHz : CodeAt prog 12728 initHzCode
  cHzLoop : CodeAt prog 12734 hzLoopCode
  cHzDone : CodeAt prog 12769 hzDoneCode
  cMscan : CodeAt prog 12780 mscanCode
  cMscanDone : CodeAt prog 12891 mscanDoneCode
  cDhLoop : CodeAt prog 12908 dhLoopCode
  cDhDone : CodeAt prog 12990 dhDoneCode
  cFsLoop : CodeAt prog 13116 fsLoopCode
  cFsDone : CodeAt prog 13379 fsDoneCode
  cHorLoop : CodeAt prog 13385 horLoopCode
  cHorDone : CodeAt prog 13500 horDoneCode

/-! ## 5. Stage-by-Stage Machine-Level Proofs -/

section StageProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem exec_hzLoop (cHz : CodeAt prog 12734 hzLoopCode) :
    ExecLeadsP prog pubIo memSize tape 12734 12769
      (fun s => s.mem (t 9) = cell 0)
      (fun s u =>
        (∀ h ≤ 32, u.mem (Hop3ProdRam.hHist + h) = cell 0) ∧
        MemAgreeOn (fun a => a ≠ t 9 ∧ a ≠ t 10 ∧
          ¬ (Hop3ProdRam.hHist ≤ a ∧ a < Hop3ProdRam.hHist + 33)) s.mem u.mem) := by
  have hsp : hzLoopCode =
      emitLoadAbs (t 9) ++ (emitBeqImm 33 12769 ++
        (emitSetCell 0 (t 10) ++ (emitStoreR0IdxFrom Hop3ProdRam.hHist (t 9) (t 10) ++
          (emitIncCell (t 9) ++ [insJmp 12734])))) := by
    simp [hzLoopCode, List.append_assoc]
  rw [hsp] at cHz
  obtain ⟨c1, r1⟩ := codeAt_split cHz (n := 3) rfl
  obtain ⟨c2, r2⟩ := codeAt_split r1 (n := 4) rfl
  obtain ⟨c3, r3⟩ := codeAt_split r2 (n := 6) rfl
  obtain ⟨c4, r4⟩ := codeAt_split r3 (n := 12) rfl
  obtain ⟨c5, c6⟩ := codeAt_split r4 (n := 9) rfl
  have hLoop : ∀ (rem : Nat) (hrem : rem ≤ 33),
      ExecLeadsP prog pubIo memSize tape 12734 12769
        (fun s => s.mem (t 9) = cell (33 - rem) ∧ ∀ h < 33 - rem, s.mem (Hop3ProdRam.hHist + h) = cell 0)
        (fun s u =>
          (∀ h ≤ 32, u.mem (Hop3ProdRam.hHist + h) = cell 0) ∧
          MemAgreeOn (fun a => a ≠ t 9 ∧ a ≠ t 10 ∧
            ¬ (Hop3ProdRam.hHist ≤ a ∧ a < Hop3ProdRam.hHist + 33)) s.mem u.mem) := by
    intro rem
    induction rem with
    | zero =>
      intro _ fuel s hp ⟨ht9, hall⟩ run
      obtain ⟨f1, s1, hf1, hs1, p1, e1, run1⟩ := exec_emitLoadAbs (by decide) c1 fuel s hp trivial run
      obtain ⟨f2, s2, hf2, hs2, run2, br⟩ := exec_emitBeqImm_split (by decide) c2 p1 run1
      rcases br with ⟨_, e2⟩ | ⟨hne, _⟩
      · refine ⟨f2, s2, by omega, by omega, by rw [e2], ⟨fun h hh => ?_, fun a _ => by rw [e2, e1]⟩, run2⟩
        rw [e2, e1]; exact hall h (by omega)
      · rw [e1, ht9] at hne; exact absurd rfl hne
    | succ rem ih =>
      intro hrem fuel s hp ⟨ht9, hall⟩ run
      set idx := 33 - (rem + 1)
      have hidx33 : idx < 33 := by omega
      obtain ⟨f1, s1, hf1, hs1, p1, e1, run1⟩ := exec_emitLoadAbs (by decide) c1 fuel s hp trivial run
      obtain ⟨f2, s2, hf2, hs2, run2, br⟩ := exec_emitBeqImm_split (by decide) c2 p1 run1
      rcases br with ⟨heq, _⟩ | ⟨_, e2⟩
      · rw [e1, ht9] at heq
        exact absurd (gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by decide) heq) (by omega)
      obtain ⟨f3, s3, hf3, hs3, p3, ⟨m3, _⟩, run3⟩ :=
        exec_setCell (by decide) c3 f2 s2 (by rw [e2]) trivial run2
      have hIdx3 : s3.mem (t 9) = cell idx := by rw [m3, memWrite_ne (by decide), e2, e1, ht9]
      have hIdxNat : (s3.mem (t 9)).c0.toNat = idx := by
        rw [hIdx3]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
      obtain ⟨f4, s4, hf4, hs4, p4, ⟨_, m4, _⟩, run4⟩ :=
        exec_emitStoreR0IdxFrom (by decide) (by decide) c4 f3 s3 p3
          (by dsimp only; rw [hIdxNat]; rw [gl_order_val]; unfold Hop3ProdRam.hHist; omega) run3
      have ht9_4 : s4.mem (t 9) = cell idx := by
        rw [m4, memWrite_ne (by rw [hIdxNat]; unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega), hIdx3]
      obtain ⟨f5, s5, hf5, hs5, p5, m5, run5⟩ := exec_incCell (by decide) c5 f4 s4 p4 ht9_4 run4
      obtain ⟨f6, s6, hf6, hs6, p6, e6, run6⟩ := exec_jmp (by decide) (codeAt_head c6) f5 s5 p5 trivial run5
      have hm6 : s6.mem = memWrite (memWrite (memWrite s.mem (t 10) (cell 0))
          (Hop3ProdRam.hHist + idx) (cell 0)) (t 9) (cell (idx + 1)) := by
        rw [e6, m5, m4, hIdxNat, Nat.add_comm idx Hop3ProdRam.hHist, m3, memWrite_same, e2, e1]; rfl
      have hinv6 : s6.mem (t 9) = cell (33 - rem) ∧ ∀ h < 33 - rem, s6.mem (Hop3ProdRam.hHist + h) = cell 0 := by
        refine ⟨by rw [hm6, memWrite_same, show idx + 1 = 33 - rem by omega], fun h hh => ?_⟩
        by_cases hhi : h = idx
        · subst hhi; rw [hm6, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega), memWrite_same]
        · rw [hm6, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
            memWrite_ne (by omega), memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega)]
          exact hall h (by omega)
      obtain ⟨f7, s7, hf7, hs7, p7, ⟨hz7, fr7⟩, run7⟩ := ih (by omega) f6 s6 p6 hinv6 run6
      refine ⟨f7, s7, by omega, by omega, p7, ⟨hz7, fun a ha => ?_⟩, run7⟩
      rw [fr7 a ha, hm6, memWrite_ne ha.1, memWrite_ne (by omega), memWrite_ne ha.2.1]
  intro fuel s hp ht9 run
  exact hLoop 33 (Nat.le_refl _) fuel s hp ⟨ht9, fun h hh => by omega⟩ run

private theorem exec_mscan {fri : FriParams} {shape : ClaimShape}
    (cLt : CodeAt prog 17823 (emitSubH3U32LtBool 17823))
    (cM : CodeAt prog 12780 mscanCode) :
    ExecLeadsP prog pubIo memSize tape 12780 12891
      (fun s => FriShapeRamInv s.mem fri shape ∧
        s.mem (t 7) = cell 0 ∧ s.mem (t 9) = cell 0 ∧
        ∀ h ≤ 32, s.mem (Hop3ProdRam.hHist + h) = cell 0)
      (fun s u =>
        u.mem (t 7) = cell (maxWidth shape) ∧
        (∀ h ≤ 32, u.mem (Hop3ProdRam.hHist + h) = cell (heightCount (pointRefs fri.logBlowup shape) h)) ∧
        MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
          a ≠ t 7 ∧ a ≠ t 9 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧
          ¬ (Hop3ProdRam.hHist ≤ a ∧ a < Hop3ProdRam.hHist + 33)) s.mem u.mem) := by
  have hsp : mscanCode =
      emitLoopCmp (t 3) (t 9) 12891 ++
      (emitLoadIdx Hop3ProdRam.matW (t 9) ++
       (emitStoreR0Abs (t 10) ++
        (emitLtBoolBranch (t 7) (t 10) 12831 ++
         (emitCopyCell (t 10) (t 7) ++
          (emitLoadIdx Hop3ProdRam.matLh (t 9) ++
           (emitStoreR0Abs (t 10) ++
            (emitLoadIdx Hop3ProdRam.matNpts (t 9) ++
             (emitStoreR0Abs (t 11) ++
              (emitLoadIdxAdd Hop3ProdRam.hHist (t 10) (t 11) (t 11) ++
               (emitStoreR0IdxFrom Hop3ProdRam.hHist (t 10) (t 11) ++
                (emitIncCell (t 9) ++ [insJmp 12780]))))))))))) := by
    simp [mscanCode, List.append_assoc]
  rw [hsp] at cM
  obtain ⟨cCmp, r1⟩ := codeAt_split cM (n := 8) rfl
  obtain ⟨cLdW, r2⟩ := codeAt_split r1 (n := 6) rfl
  obtain ⟨cStW, r3⟩ := codeAt_split r2 (n := 5) rfl
  obtain ⟨cLtW, r4⟩ := codeAt_split r3 (n := 24) rfl
  obtain ⟨cUpW, r5⟩ := codeAt_split r4 (n := 8) rfl
  obtain ⟨cLdLh, r6⟩ := codeAt_split r5 (n := 6) rfl
  obtain ⟨cStLh, r7⟩ := codeAt_split r6 (n := 5) rfl
  obtain ⟨cLdNp, r8⟩ := codeAt_split r7 (n := 6) rfl
  obtain ⟨cStNp, r9⟩ := codeAt_split r8 (n := 5) rfl
  obtain ⟨cAddH, r10⟩ := codeAt_split r9 (n := 16) rfl
  obtain ⟨cStH, r11⟩ := codeAt_split r10 (n := 12) rfl
  obtain ⟨cInc, cJmp⟩ := codeAt_split r11 (n := 9) rfl
  set mats := shape.flatten
  have hFrameM : ∀ (m0 m1 : Mem),
      MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
        a ≠ t 7 ∧ a ≠ t 9 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧
        ¬ (Hop3ProdRam.hHist ≤ a ∧ a < Hop3ProdRam.hHist + 33)) m0 m1 →
      FriShapeRamInv m0 fri shape → FriShapeRamInv m1 fri shape := fun m0 m1 hfr hs =>
    frame_congr_shape (memAgreeOn_mono (fun a ha => by
      unfold frame at ha
      refine ⟨ha.1, ha.2.1, ha.2.2.1, ?_, ?_, ?_, ?_, ha.2.2.2.1⟩ <;>
        (have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)) hfr) hs
  have hLoop : ∀ (rem : Nat) (hrem : rem ≤ mats.length),
      ExecLeadsP prog pubIo memSize tape 12780 12891
        (fun s => FriShapeRamInv s.mem fri shape ∧
          s.mem (t 9) = cell (mats.length - rem) ∧
          s.mem (t 7) = cell (((mats.take (mats.length - rem)).map (·.width)).foldl max 0) ∧
          ((mats.take (mats.length - rem)).map (·.width)).foldl max 0 < 2 ^ 32 ∧
          ∀ h ≤ 32, s.mem (Hop3ProdRam.hHist + h) =
            cell (matOidxPrefix fri.logBlowup mats h (mats.length - rem)))
        (fun s u =>
          u.mem (t 7) = cell (maxWidth shape) ∧
          (∀ h ≤ 32, u.mem (Hop3ProdRam.hHist + h) = cell (heightCount (pointRefs fri.logBlowup shape) h)) ∧
          MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
            a ≠ t 7 ∧ a ≠ t 9 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧
            ¬ (Hop3ProdRam.hHist ≤ a ∧ a < Hop3ProdRam.hHist + 33)) s.mem u.mem) := by
    intro rem
    induction rem with
    | zero =>
      intro _ fuel s hp ⟨hs, ht9, ht7, _, hhist⟩ run
      have hcap : mats.length ≤ Hop3ProdRam.maxMats := hs.matsCap
      obtain ⟨f1, s1, hf1, hs1, p1, m1, run1⟩ :=
        exec_loopCmp (lim := mats.length) (idx := mats.length) (by decide) (by decide) (by decide)
          (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega)
          (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega) cCmp
          fuel s hp ⟨hs.memTotalMats, by simpa using ht9⟩ run
      rw [ite_eq_left rfl] at p1
      refine ⟨f1, s1, by omega, by omega, p1, ⟨?_, ?_, fun _ _ => by rw [m1]⟩, run1⟩
      · rw [m1, ht7, Nat.sub_zero, List.take_length, maxWidth_eq_foldl]
      · intro h hh
        rw [m1, hhist h hh, Nat.sub_zero, matOidxPrefix, List.take_length, heightCount_pointRefs]
    | succ rem ih =>
      intro hrem fuel s hp ⟨hs, ht9, ht7, hw32, hhist⟩ run
      set k := mats.length - (rem + 1)
      have hkLt : k < mats.length := by omega
      have hcap : mats.length ≤ Hop3ProdRam.maxMats := hs.matsCap
      have hms := hs.matsOk k hkLt
      set ms := mats[k]
      have hmsLh32 : ms.logDegree + fri.logBlowup ≤ 32 := hms.1
      obtain ⟨f1, s1, hf1, hs1, p1, m1, run1⟩ :=
        exec_loopCmp (lim := mats.length) (idx := k) (by decide) (by decide) (by decide)
          (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega)
          (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega) cCmp
          fuel s hp ⟨hs.memTotalMats, ht9⟩ run
      rw [ite_eq_right (by omega)] at p1
      have hkNat : (s1.mem (t 9)).c0.toNat = k := by
        rw [m1, ht9]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega)
      obtain ⟨f2, s2, hf2, hs2, p2, ⟨_, _, v2, m2, _, _⟩, run2⟩ :=
        exec_emitLoadIdx (by decide) cLdW f1 s1 p1
          (by dsimp only; rw [hkNat]; rw [gl_order_val]; unfold Hop3ProdRam.matW Hop3ProdRam.maxMats at *; omega) run1
      obtain ⟨f3, s3, hf3, hs3, p3, e3, run3⟩ := exec_emitStoreR0Abs (by decide) cStW f2 s2 p2 trivial run2
      have hm3 : s3.mem = memWrite s.mem (t 10) (cell ms.width) := by
        rw [e3, m2, m1, v2, hkNat, m1, Nat.add_comm k Hop3ProdRam.matW, hms.2.2.2.2.2.1]; rfl
      set curW := ((mats.take k).map (·.width)).foldl max 0
      obtain ⟨f4, s4, hf4, hs4, p4, fr4, run4⟩ :=
        exec_ltBoolBranch (a := curW) (b := ms.width) (by decide) (by decide) (by decide)
          (by decide) (by decide) hw32 hms.2.1 cLt cLtW f3 s3 p3
          ⟨by rw [hm3, memWrite_ne (by decide), ht7], by rw [hm3, memWrite_same]⟩ run3
      -- Merge the `if curW < ms.width` update at `12831` (`p4_ms_wkeep`):
      have hKeepS : ∃ f5 s5, f5 ≤ f4 ∧ s4.step ≤ s5.step ∧ s5.pc = 12831 ∧
          s5.mem (t 7) = cell (max curW ms.width) ∧
          MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
            a ≠ t 7 ∧ a ≠ t 10) s.mem s5.mem ∧
          runMicroVmFuel prog pubIo memSize tape f5 s5 = some true := by
        by_cases hlt : curW < ms.width
        · rw [ite_eq_left hlt] at p4
          obtain ⟨f5, s5, hf5, hs5, p5, m5, run5⟩ := exec_copyCell (by decide) (by decide) cUpW f4 s4 p4 trivial run4
          refine ⟨f5, s5, Nat.le_of_lt hf5, Nat.le_of_lt hs5, p5, ?_, fun a ⟨h0, h1, h2, h7, h10⟩ => ?_, run5⟩
          · rw [m5, memWrite_same, fr4 (t 10) (by decide), hm3, memWrite_same, Nat.max_eq_right (Nat.le_of_lt hlt)]; rfl
          · rw [m5, memWrite_ne h7, fr4 a ⟨h0, h1, h2⟩, hm3, memWrite_ne h10]
        · rw [ite_eq_right hlt] at p4
          refine ⟨f4, s4, Nat.le_refl _, Nat.le_refl _, p4, ?_, fun a ⟨h0, h1, h2, _, h10⟩ => ?_, run4⟩
          · rw [fr4 (t 7) (by decide), hm3, memWrite_ne (by decide), ht7, Nat.max_eq_left (by omega)]
          · rw [fr4 a ⟨h0, h1, h2⟩, hm3, memWrite_ne h10]
      obtain ⟨f5, s5, hf5, hs5, p5, ht7_5, fr5, run5⟩ := hKeepS
      have ht9_5 : s5.mem (t 9) = cell k := (fr5 (t 9) (by decide)).trans ht9
      have hk5 : (s5.mem (t 9)).c0.toNat = k := by
        rw [ht9_5]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega)
      obtain ⟨f6, s6, hf6, hs6, p6, ⟨_, _, v6, m6, _, _⟩, run6⟩ :=
        exec_emitLoadIdx (by decide) cLdLh f5 s5 p5
          (by dsimp only; rw [hk5]; rw [gl_order_val]; unfold Hop3ProdRam.matLh Hop3ProdRam.maxMats at *; omega) run5
      obtain ⟨f7, s7, hf7, hs7, p7, e7, run7⟩ := exec_emitStoreR0Abs (by decide) cStLh f6 s6 p6 trivial run6
      set lh := ms.logDegree + fri.logBlowup
      have hm7 : s7.mem = memWrite s5.mem (t 10) (cell lh) := by
        rw [e7, m6, v6, hk5, Nat.add_comm k Hop3ProdRam.matLh,
          fr5 (Hop3ProdRam.matLh + k) (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matLh; omega),
          hms.2.2.2.2.1]; rfl
      have hk7 : (s7.mem (t 9)).c0.toNat = k := by
        rw [hm7, memWrite_ne (by decide), ht9_5]
        exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega)
      obtain ⟨f8, s8, hf8, hs8, p8, ⟨_, _, v8, m8, _, _⟩, run8⟩ :=
        exec_emitLoadIdx (by decide) cLdNp f7 s7 p7
          (by dsimp only; rw [hk7]; rw [gl_order_val]; unfold Hop3ProdRam.matNpts Hop3ProdRam.maxMats at *; omega) run7
      obtain ⟨f9, s9, hf9, hs9, p9, e9, run9⟩ := exec_emitStoreR0Abs (by decide) cStNp f8 s8 p8 trivial run8
      have hm9 : s9.mem = memWrite s7.mem (t 11) (cell ms.numPoints) := by
        rw [e9, m8, v8, hk7, Nat.add_comm k Hop3ProdRam.matNpts, hm7,
          memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matNpts; omega),
          fr5 (Hop3ProdRam.matNpts + k) (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matNpts; omega),
          hms.2.2.2.2.2.2]; rfl
      have hLhOrd : lh + Hop3ProdRam.hHist < Goldilocks.order := by
        rw [gl_order_val]; unfold Hop3ProdRam.hHist; omega
      have hHist9 : s9.mem (lh + Hop3ProdRam.hHist) = cell (matOidxPrefix fri.logBlowup mats lh k) := by
        rw [hm9, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
          hm7, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
          fr5 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
          Nat.add_comm lh Hop3ProdRam.hHist, hhist lh hms.1]
      obtain ⟨f10, s10, hf10, hs10, p10, m10, run10⟩ :=
        exec_loadIdxAdd (idx := lh) (v := matOidxPrefix fri.logBlowup mats lh k) (addVal := ms.numPoints)
          (by decide) (by decide) (by decide) hLhOrd cAddH f9 s9 p9
          ⟨by rw [hm9, memWrite_ne (by decide), hm7, memWrite_same], hHist9, by rw [hm9, memWrite_same]⟩ run9
      have hLh10 : (s10.mem (t 10)).c0.toNat = lh := by
        rw [m10, memWrite_ne (by decide), hm9, memWrite_ne (by decide), hm7, memWrite_same]
        exact gl_toNat_ofNat_of_lt (by have := hms.1; rw [gl_order_val]; omega)
      obtain ⟨f11, s11, hf11, hs11, p11, ⟨_, m11, _⟩, run11⟩ :=
        exec_emitStoreR0IdxFrom (by decide) (by decide) cStH f10 s10 p10
          (by dsimp only; rw [hLh10]; exact hLhOrd) run10
      have ht9_11 : s11.mem (t 9) = cell k := by
        rw [m11, memWrite_ne (by rw [hLh10]; unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
          m10, memWrite_ne (by decide), hm9, memWrite_ne (by decide), hm7, memWrite_ne (by decide), ht9_5]
      obtain ⟨f12, s12, hf12, hs12, p12, m12, run12⟩ := exec_incCell (by decide) cInc f11 s11 p11 ht9_11 run11
      obtain ⟨f13, s13, hf13, hs13, p13, e13, run13⟩ := exec_jmp (by decide) (codeAt_head cJmp) f12 s12 p12 trivial run12
      have hFr13 : MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
          a ≠ t 7 ∧ a ≠ t 9 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧
          ¬ (Hop3ProdRam.hHist ≤ a ∧ a < Hop3ProdRam.hHist + 33)) s.mem s13.mem := by
        intro a ⟨h0, h1, h2, h7, h9, h10, h11, hH⟩
        have hneH : a ≠ lh + Hop3ProdRam.hHist := by have := hms.1; omega
        rw [e13, m12, memWrite_ne h9, m11, hLh10, memWrite_ne hneH,
          m10, memWrite_ne h11, hm9, memWrite_ne h11, hm7, memWrite_ne h10,
          fr5 a ⟨h0, h1, h2, h7, h10⟩]
      have hkSucc : k + 1 = mats.length - rem := by omega
      have htakeSucc : mats.take (mats.length - rem) = mats.take k ++ [ms] := by
        rw [← hkSucc, List.take_succ_eq_append_getElem hkLt]
      have ht7_13 : s13.mem (t 7) = cell (((mats.take (mats.length - rem)).map (·.width)).foldl max 0) := by
        rw [htakeSucc, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
        rw [e13, m12, memWrite_ne (by decide), m11, hLh10,
          memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
          m10, memWrite_ne (by decide), hm9, memWrite_ne (by decide), hm7, memWrite_ne (by decide), ht7_5]
      have hw32' : ((mats.take (mats.length - rem)).map (·.width)).foldl max 0 < 2 ^ 32 := by
        rw [htakeSucc, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
        have := hms.2.1; omega
      have hhist13 : ∀ h ≤ 32, s13.mem (Hop3ProdRam.hHist + h) =
          cell (matOidxPrefix fri.logBlowup mats h (mats.length - rem)) := by
        intro h hh
        have hpref : matOidxPrefix fri.logBlowup mats h (mats.length - rem) =
            matOidxPrefix fri.logBlowup mats h k + (if lh = h then ms.numPoints else 0) := by
          unfold matOidxPrefix
          rw [htakeSucc, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rw [hpref]
        by_cases hhl : h = lh
        · subst hhl
          rw [ite_eq_left rfl, Nat.add_comm]
          rw [e13, m12, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
            m11, hLh10, Nat.add_comm lh Hop3ProdRam.hHist, memWrite_same, m10, memWrite_same, Nat.add_comm]; rfl
        · rw [ite_eq_right (Ne.symm hhl), Nat.add_zero]
          rw [e13, m12, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
            m11, hLh10, memWrite_ne (by omega), m10,
            memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
            hm9, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
            hm7, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
            fr5 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
            hhist h hh]
      obtain ⟨f14, s14, hf14, hs14, p14, ⟨w14, hh14, fr14⟩, run14⟩ :=
        ih (by omega) f13 s13 p13
          ⟨hFrameM s.mem s13.mem hFr13 hs,
           by rw [e13, m12, memWrite_same, hkSucc], ht7_13, hw32', hhist13⟩ run13
      exact ⟨f14, s14, by omega, by omega, p14, ⟨w14, hh14, memAgreeOn_trans hFr13 fr14⟩, run14⟩
  intro fuel s hp ⟨hs, ht7, ht9, hhist⟩ run
  exact hLoop mats.length (Nat.le_refl _) fuel s hp
    ⟨hs, by simpa using ht9, by simpa using ht7, by simp,
     fun h hh => by simpa [matOidxPrefix] using hhist h hh⟩ run

private theorem exec_dhLoop {fri : FriParams} {shape : ClaimShape}
    (cLt : CodeAt prog 17823 (emitSubH3U32LtBool 17823))
    (cDh : CodeAt prog 12908 dhLoopCode) :
    ExecLeadsP prog pubIo memSize tape 12908 12990
      (fun s => FriShapeRamInv s.mem fri shape ∧
        s.mem (t 8) = cell 0 ∧ s.mem (t 9) = cell 0 ∧ s.mem (t 10) = cell 33 ∧
        ∀ h ≤ 32, s.mem (Hop3ProdRam.hHist + h) = cell (heightCount (pointRefs fri.logBlowup shape) h))
      (fun s u =>
        let dh := distinctLogHeights fri.logBlowup shape
        u.mem (t 8) = cell (maxOpeningsPerHeight fri.logBlowup shape) ∧
        u.mem (t 9) = cell dh.length ∧
        (∀ (i : Nat) (hi : i < dh.length), u.mem (Hop3ProdRam.distH + i) = cell dh[i]) ∧
        MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
          a ≠ t 8 ∧ a ≠ t 9 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧
          ¬ (Hop3ProdRam.distH ≤ a ∧ a < Hop3ProdRam.distH + 33)) s.mem u.mem) := by
  have hsp : dhLoopCode =
      emitLoadAbs (t 10) ++
      (emitBeqImm 0 12990 ++
       ([insSubi 1] ++
        (emitStoreR0Abs (t 10) ++
         (emitLoadIdx Hop3ProdRam.hHist (t 10) ++
          (emitBeqImm 0 12908 ++
           (emitStoreR0Abs (t 11) ++
            (emitLtBoolBranch (t 8) (t 11) 12968 ++
             (emitCopyCell (t 11) (t 8) ++
              (emitStoreR0IdxFrom Hop3ProdRam.distH (t 9) (t 10) ++
               (emitIncCell (t 9) ++ [insJmp 12908])))))))))) := by
    simp [dhLoopCode, List.append_assoc]
  rw [hsp] at cDh
  obtain ⟨cLd10, r1⟩ := codeAt_split cDh (n := 3) rfl
  obtain ⟨cBeq0, r2⟩ := codeAt_split r1 (n := 4) rfl
  obtain ⟨cSub1, r3⟩ := codeAt_split r2 (n := 1) rfl
  obtain ⟨cSt10, r4⟩ := codeAt_split r3 (n := 5) rfl
  obtain ⟨cLdH, r5⟩ := codeAt_split r4 (n := 6) rfl
  obtain ⟨cBeqH, r6⟩ := codeAt_split r5 (n := 4) rfl
  obtain ⟨cSt11, r7⟩ := codeAt_split r6 (n := 5) rfl
  obtain ⟨cLt8, r8⟩ := codeAt_split r7 (n := 24) rfl
  obtain ⟨cUp8, r9⟩ := codeAt_split r8 (n := 8) rfl
  obtain ⟨cStD, r10⟩ := codeAt_split r9 (n := 12) rfl
  obtain ⟨cInc9, cJmp⟩ := codeAt_split r10 (n := 9) rfl
  set hc := heightCount (pointRefs fri.logBlowup shape)
  set fullDh := (descRange 33).filter (fun h => decide (hc h ≠ 0))
  have hdesc0 : descRange 0 = [] := rfl
  have hdescSucc : ∀ n, descRange (n + 1) = n :: descRange n := fun _ => rfl
  have hdescLen : ∀ n, (descRange n).length = n := by
    intro n; induction n with | zero => rfl | succ n ih => simp [hdescSucc, ih]
  have hFullDhLen : fullDh.length ≤ 33 := by
    have := List.length_filter_le (fun h => decide (hc h ≠ 0)) (descRange 33)
    rw [hdescLen 33] at this; exact this
  have hSub32 : ∀ (n : Nat), (Goldilocks.ofNat (n + 1)).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat n := fun n => by
    apply toZMod_injective
    rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]; push_cast; ring
  have hLoop : ∀ (rem : Nat) (hrem : rem ≤ 33) (pref : List Nat) (curMax : Nat),
      pref ++ (descRange rem).filter (fun h => decide (hc h ≠ 0)) = fullDh →
      ((descRange rem).map hc).foldl max curMax = ((descRange 33).map hc).foldl max 0 →
      curMax < 2 ^ 32 →
      ExecLeadsP prog pubIo memSize tape 12908 12990
        (fun s => FriShapeRamInv s.mem fri shape ∧
          s.mem (t 8) = cell curMax ∧ s.mem (t 9) = cell pref.length ∧ s.mem (t 10) = cell rem ∧
          (∀ (i : Nat) (hi : i < pref.length), s.mem (Hop3ProdRam.distH + i) = cell pref[i]) ∧
          (∀ h ≤ 32, s.mem (Hop3ProdRam.hHist + h) = cell (hc h)))
        (fun s u =>
          u.mem (t 8) = cell (maxOpeningsPerHeight fri.logBlowup shape) ∧
          u.mem (t 9) = cell (distinctLogHeights fri.logBlowup shape).length ∧
          (∀ (i : Nat) (hi : i < (distinctLogHeights fri.logBlowup shape).length),
            u.mem (Hop3ProdRam.distH + i) = cell (distinctLogHeights fri.logBlowup shape)[i]) ∧
          MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
            a ≠ t 8 ∧ a ≠ t 9 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧
            ¬ (Hop3ProdRam.distH ≤ a ∧ a < Hop3ProdRam.distH + 33)) s.mem u.mem) := by
    intro rem
    induction rem with
    | zero =>
      intro _ pref curMax hpref hmax _ fuel s hp ⟨hs, ht8, ht9, ht10, hdist, _⟩ run
      have h32 : ∀ m ∈ shape.flatten, m.logDegree + fri.logBlowup ≤ 32 := fun m hm => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm; exact (hs.matsOk k hk).1
      have hpos : ∀ m ∈ shape.flatten, 1 ≤ m.numPoints := fun m hm => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm; exact (hs.matsOk k hk).2.2.1
      have hDhEq : distinctLogHeights fri.logBlowup shape = pref := by
        rw [distinctLogHeights_eq_descRange_filter h32 hpos]
        rw [hdesc0, List.filter_nil, List.append_nil] at hpref
        exact hpref.symm
      have hMaxEq : maxOpeningsPerHeight fri.logBlowup shape = curMax := by
        rw [maxOpeningsPerHeight_eq_descRange_foldl h32]
        rw [hdesc0, List.map_nil, List.foldl_nil] at hmax
        exact hmax.symm
      obtain ⟨f1, s1, hf1, hs1, p1, e1, run1⟩ := exec_emitLoadAbs (by decide) cLd10 fuel s hp trivial run
      obtain ⟨f2, s2, hf2, hs2, run2, br⟩ := exec_emitBeqImm_split (by decide) cBeq0 p1 run1
      rcases br with ⟨_, e2⟩ | ⟨hne, _⟩
      · refine ⟨f2, s2, by omega, by omega, by rw [e2], ⟨?_, ?_, ?_, fun _ _ => by rw [e2, e1]⟩, run2⟩
        · rw [e2, e1, ht8, hMaxEq]
        · rw [e2, e1, ht9, hDhEq]
        · intro i hi; rw [e2, e1]; simp only [hDhEq] at hi ⊢; exact hdist i hi
      · rw [e1, ht10] at hne; exact absurd rfl hne
    | succ rem ih =>
      intro hrem pref curMax hpref hmax hcur32 fuel s hp ⟨hs, ht8, ht9, ht10, hdist, hhist⟩ run
      have hprefLen : pref.length ≤ 33 := by
        have hlen := congrArg List.length hpref
        rw [List.length_append] at hlen; omega
      have hcnt32 : hc rem < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (heightCount_pointRefs_le_total fri.logBlowup shape rem) hs.ptsCap
      obtain ⟨f1, s1, hf1, hs1, p1, e1, run1⟩ := exec_emitLoadAbs (by decide) cLd10 fuel s hp trivial run
      obtain ⟨f2, s2, hf2, hs2, run2, br⟩ := exec_emitBeqImm_split (by decide) cBeq0 p1 run1
      rcases br with ⟨heq, _⟩ | ⟨_, e2⟩
      · rw [e1, ht10] at heq
        exact absurd (gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by decide) heq) (by omega)
      obtain ⟨f3, s3, hf3, hs3, p3, e3, run3⟩ := exec_subi 1 (codeAt_head cSub1) f2 s2 (by rw [e2]) trivial run2
      obtain ⟨f4, s4, hf4, hs4, p4, e4, run4⟩ := exec_emitStoreR0Abs (by decide) cSt10 f3 s3 p3 trivial run3
      have hm4 : s4.mem = memWrite s.mem (t 10) (cell rem) := by
        rw [e4, e3, e2, e1]; dsimp only; rw [ht10]; simp only [cell, GoldilocksExt5.embed, hSub32]
      have hremNat : (s4.mem (t 10)).c0.toNat = rem := by
        rw [hm4, memWrite_same]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
      obtain ⟨f5, s5, hf5, hs5, p5, ⟨_, _, v5, m5, _, _⟩, run5⟩ :=
        exec_emitLoadIdx (by decide) cLdH f4 s4 p4
          (by dsimp only; rw [hremNat]; rw [gl_order_val]; unfold Hop3ProdRam.hHist; omega) run4
      have hr0_5 : s5.r0 = Goldilocks.ofNat (hc rem) := by
        rw [v5, hremNat, hm4, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
          Nat.add_comm rem Hop3ProdRam.hHist, hhist rem (by omega)]; rfl
      obtain ⟨f6, s6, hf6, hs6, run6, br6⟩ := exec_emitBeqImm_split (by decide) cBeqH p5 run5
      by_cases hzero : hc rem = 0
      · rcases br6 with ⟨_, e6⟩ | ⟨hne, _⟩
        · have hpref' : pref ++ (descRange rem).filter (fun h => decide (hc h ≠ 0)) = fullDh := by
            rw [hdescSucc rem, List.filter_cons, show decide (hc rem ≠ 0) = false by simp [hzero]] at hpref
            exact hpref
          have hmax' : ((descRange rem).map hc).foldl max curMax = ((descRange 33).map hc).foldl max 0 := by
            rw [hdescSucc rem, List.map_cons, List.foldl_cons, hzero, Nat.max_eq_left (Nat.zero_le _)] at hmax
            exact hmax
          have hFr6 : MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
              a ≠ t 8 ∧ a ≠ t 9 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧
              ¬ (Hop3ProdRam.distH ≤ a ∧ a < Hop3ProdRam.distH + 33)) s.mem s6.mem :=
            fun a ha => by rw [e6, m5, hm4, memWrite_ne ha.2.2.2.2.2.1]
          have hs6 : FriShapeRamInv s6.mem fri shape :=
            frame_congr_shape (memAgreeOn_mono (fun a ha => by
              unfold frame at ha
              refine ⟨ha.1, ha.2.1, ha.2.2.1, ?_, ?_, ?_, ?_, ha.2.2.2.2.1⟩ <;>
                (have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)) hFr6) hs
          obtain ⟨f7, s7, hf7, hs7, p7, ⟨w7, c7, d7, fr7⟩, run7⟩ :=
            ih (by omega) pref curMax hpref' hmax' hcur32 f6 s6 (by rw [e6])
              ⟨hs6,
               by rw [e6, m5, hm4, memWrite_ne (by decide), ht8],
               by rw [e6, m5, hm4, memWrite_ne (by decide), ht9],
               by rw [e6, m5, hm4, memWrite_same],
               fun i hi => by
                 rw [e6, m5, hm4, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega), hdist i hi],
               fun h hh => by
                 rw [e6, m5, hm4, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega), hhist h hh]⟩ run6
          exact ⟨f7, s7, by omega, by omega, p7, ⟨w7, c7, d7, memAgreeOn_trans hFr6 fr7⟩, run7⟩
        · rw [hr0_5, hzero] at hne; exact absurd rfl hne
      · rcases br6 with ⟨heq, _⟩ | ⟨_, e6⟩
        · rw [hr0_5] at heq
          exact absurd (gl_ofNat_inj_of_lt (Nat.lt_trans hcnt32 gl_two32_lt_order) (by decide) heq) hzero
        obtain ⟨f7, s7, hf7, hs7, p7, e7, run7⟩ := exec_emitStoreR0Abs (by decide) cSt11 f6 s6 (by rw [e6]) trivial run6
        have hm7 : s7.mem = memWrite (memWrite s.mem (t 10) (cell rem)) (t 11) (cell (hc rem)) := by
          rw [e7, e6, m5, hm4]; dsimp only; rw [hr0_5]
        obtain ⟨f8, s8, hf8, hs8, p8, fr8, run8⟩ :=
          exec_ltBoolBranch (a := curMax) (b := hc rem) (by decide) (by decide) (by decide)
            (by decide) (by decide) hcur32 hcnt32 cLt cLt8 f7 s7 p7
            ⟨by rw [hm7, memWrite_ne (by decide), memWrite_ne (by decide), ht8], by rw [hm7, memWrite_same]⟩ run7
        have hKeep : ∃ f9 s9, f9 ≤ f8 ∧ s8.step ≤ s9.step ∧ s9.pc = 12968 ∧
            s9.mem (t 8) = cell (max curMax (hc rem)) ∧
            MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
              a ≠ t 8 ∧ a ≠ t 10 ∧ a ≠ t 11) s.mem s9.mem ∧
            s9.mem (t 10) = cell rem ∧
            runMicroVmFuel prog pubIo memSize tape f9 s9 = some true := by
          by_cases hlt : curMax < hc rem
          · rw [ite_eq_left hlt] at p8
            obtain ⟨f9, s9, hf9, hs9, p9, m9, run9⟩ := exec_copyCell (by decide) (by decide) cUp8 f8 s8 p8 trivial run8
            refine ⟨f9, s9, Nat.le_of_lt hf9, Nat.le_of_lt hs9, p9, ?_, fun a ⟨h0, h1, h2, h8, h10, h11⟩ => ?_, ?_, run9⟩
            · rw [m9, memWrite_same, fr8 (t 11) (by decide), hm7, memWrite_same, Nat.max_eq_right (Nat.le_of_lt hlt)]; rfl
            · rw [m9, memWrite_ne h8, fr8 a ⟨h0, h1, h2⟩, hm7, memWrite_ne h11, memWrite_ne h10]
            · rw [m9, memWrite_ne (by decide), fr8 (t 10) (by decide), hm7, memWrite_ne (by decide), memWrite_same]
          · rw [ite_eq_right hlt] at p8
            refine ⟨f8, s8, Nat.le_refl _, Nat.le_refl _, p8, ?_, fun a ⟨h0, h1, h2, _, h10, h11⟩ => ?_, ?_, run8⟩
            · rw [fr8 (t 8) (by decide), hm7, memWrite_ne (by decide), memWrite_ne (by decide), ht8, Nat.max_eq_left (by omega)]
            · rw [fr8 a ⟨h0, h1, h2⟩, hm7, memWrite_ne h11, memWrite_ne h10]
            · rw [fr8 (t 10) (by decide), hm7, memWrite_ne (by decide), memWrite_same]
        obtain ⟨f9, s9, hf9, hs9, p9, ht8_9, fr9, ht10_9, run9⟩ := hKeep
        have ht9_9 : s9.mem (t 9) = cell pref.length := (fr9 (t 9) (by decide)).trans ht9
        have hpNat : (s9.mem (t 9)).c0.toNat = pref.length := by
          rw [ht9_9]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
        obtain ⟨f10, s10, hf10, hs10, p10, ⟨_, m10, _⟩, run10⟩ :=
          exec_emitStoreR0IdxFrom (by decide) (by decide) cStD f9 s9 p9
            (by dsimp only; rw [hpNat]; rw [gl_order_val]; unfold Hop3ProdRam.distH; omega) run9
        have ht9_10 : s10.mem (t 9) = cell pref.length := by
          rw [m10, memWrite_ne (by rw [hpNat]; unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega), ht9_9]
        obtain ⟨f11, s11, hf11, hs11, p11, m11, run11⟩ := exec_incCell (by decide) cInc9 f10 s10 p10 ht9_10 run10
        obtain ⟨f12, s12, hf12, hs12, p12, e12, run12⟩ := exec_jmp (by decide) (codeAt_head cJmp) f11 s11 p11 trivial run11
        have hpref' : (pref ++ [rem]) ++ (descRange rem).filter (fun h => decide (hc h ≠ 0)) = fullDh := by
          have hdt : decide (hc rem ≠ 0) = true := decide_eq_true hzero
          rw [hdescSucc rem, List.filter_cons, hdt] at hpref
          simpa only [ite_true, List.append_assoc, List.singleton_append] using hpref
        have hFr12 : MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
            a ≠ t 8 ∧ a ≠ t 9 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧
            ¬ (Hop3ProdRam.distH ≤ a ∧ a < Hop3ProdRam.distH + 33)) s.mem s12.mem := by
          intro a ⟨h0, h1, h2, h8, h9, h10, h11, hD⟩
          have hneD : a ≠ pref.length + Hop3ProdRam.distH := by
            have hlen := congrArg List.length hpref'
            simp only [List.length_append, List.length_singleton] at hlen
            omega
          rw [e12, m11, memWrite_ne h9, m10, hpNat, memWrite_ne hneD, fr9 a ⟨h0, h1, h2, h8, h10, h11⟩]
        have hs12 : FriShapeRamInv s12.mem fri shape :=
          frame_congr_shape (memAgreeOn_mono (fun a ha => by
            unfold frame at ha
            refine ⟨ha.1, ha.2.1, ha.2.2.1, ?_, ?_, ?_, ?_, ha.2.2.2.2.1⟩ <;>
              (have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)) hFr12) hs
        have hmax' : ((descRange rem).map hc).foldl max (max curMax (hc rem)) =
            ((descRange 33).map hc).foldl max 0 := by
          rw [hdescSucc rem, List.map_cons, List.foldl_cons] at hmax
          exact hmax
        have hdist12 : ∀ (i : Nat) (hi : i < (pref ++ [rem]).length),
            s12.mem (Hop3ProdRam.distH + i) = cell (pref ++ [rem])[i] := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hilt : i < pref.length
          · rw [List.getElem_append_left hilt, e12, m11,
              memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega),
              m10, hpNat, memWrite_ne (by omega),
              fr9 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega),
              hdist i hilt]
          · have hieq : i = pref.length := by omega
            subst hieq
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            rw [e12, m11, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega),
              m10, hpNat, Nat.add_comm pref.length Hop3ProdRam.distH, memWrite_same, ht10_9]; rfl
        have hhist12 : ∀ h ≤ 32, s12.mem (Hop3ProdRam.hHist + h) = cell (hc h) := fun h hh => by
          rw [hFr12 _ (by
            unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH Hop3ProdRam.hHist
            omega), hhist h hh]
        obtain ⟨f13, s13, hf13, hs13, p13, ⟨w13, c13, d13, fr13⟩, run13⟩ :=
          ih (by omega) (pref ++ [rem]) (max curMax (hc rem)) hpref' hmax' (by omega) f12 s12 p12
            ⟨hs12,
             by rw [e12, m11, memWrite_ne (by decide), m10, hpNat,
               memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega), ht8_9],
             by rw [e12, m11, memWrite_same, List.length_append, List.length_singleton],
             by rw [e12, m11, memWrite_ne (by decide), m10, hpNat,
               memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega), ht10_9],
             hdist12, hhist12⟩ run12
        exact ⟨f13, s13, by omega, by omega, p13, ⟨w13, c13, d13, memAgreeOn_trans hFr12 fr13⟩, run13⟩
  intro fuel s hp ⟨hs, ht8, ht9, ht10, hhist⟩ run
  exact hLoop 33 (Nat.le_refl _) [] 0 rfl rfl (by decide) fuel s hp
    ⟨hs, ht8, ht9, ht10, (fun _ hi => by cases hi), hhist⟩ run

private theorem exec_dhDone {fri : FriParams} {shape : ClaimShape}
    (hf : FailTrap prog 24868)
    (cAss : CodeAt prog 20926 (emitSubAssertU32Lt 24868))
    (cD : CodeAt prog 12990 dhDoneCode) :
    ExecLeadsP prog pubIo memSize tape 12990 13116
      (fun s =>
        let dh := distinctLogHeights fri.logBlowup shape
        Hop3FriRamInv s.mem fri ∧
        s.mem (t 7) = cell (maxWidth shape) ∧
        s.mem (t 8) = cell (maxOpeningsPerHeight fri.logBlowup shape) ∧
        s.mem (t 9) = cell dh.length ∧
        (∀ (i : Nat) (hi : i < dh.length), s.mem (Hop3ProdRam.distH + i) = cell dh[i]) ∧
        maxWidth shape < 2 ^ 32 ∧ maxOpeningsPerHeight fri.logBlowup shape < 2 ^ 32 ∧
        ∀ h ∈ dh, h ≤ 32)
      (fun s u =>
        shape.flatten ≠ [] ∧
        (∀ m ∈ shape.flatten, fri.logFinalHeight ≤ m.logDegree + fri.logBlowup) ∧
        maxWidth shape ≤ Hop3ProdRam.maxWidth ∧
        maxOpeningsPerHeight fri.logBlowup shape ≤ Hop3ProdRam.maxOpen ∧
        u.mem (t 5) = cell (logMaxHeight fri.logBlowup shape) ∧
        u.mem (t 6) = cell 0 ∧
        u.mem Hop3ProdRam.friCum = cell 0 ∧
        u.mem (t 10) = cell (logMaxHeight fri.logBlowup shape) ∧
        u.mem (t 11) = cell 1 ∧
        MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧
          a ≠ t 5 ∧ a ≠ t 6 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧ a ≠ Hop3ProdRam.friCum) s.mem u.mem) := by
  have hsp : dhDoneCode =
      emitLoadAbs (t 9) ++
      (emitBeqImm 0 24868 ++
       (emitAssertLeImm 20926 (t 7) Hop3ProdRam.maxWidth ++
        (emitAssertLeImm 20926 (t 8) Hop3ProdRam.maxOpen ++
         (emitCopyCell Hop3ProdRam.distH (t 5) ++
          (emitAssertLeAddr 20926 Hop3ProdRam.pLogFinH (t 5) ++
           (emitLoadAbs (t 9) ++
            ([insSubi 1] ++
             (emitStoreR0Abs (t 10) ++
              (emitLoadIdx Hop3ProdRam.distH (t 10) ++
               (emitStoreR0Abs (t 10) ++
                (emitAssertLeAddr 20926 Hop3ProdRam.pLogFinH (t 10) ++
                 (emitSetCell 0 (t 6) ++
                  (emitStoreR0Abs Hop3ProdRam.friCum ++
                   (emitCopyCell (t 5) (t 10) ++ emitSetCell 1 (t 11))))))))))))))) := by
    simp [dhDoneCode, List.append_assoc]
  rw [hsp] at cD
  obtain ⟨cLd9, r1⟩ := codeAt_split cD (n := 3) rfl
  obtain ⟨cNz, r2⟩ := codeAt_split r1 (n := 4) rfl
  obtain ⟨cMW, r3⟩ := codeAt_split r2 (n := 15) rfl
  obtain ⟨cMO, r4⟩ := codeAt_split r3 (n := 15) rfl
  obtain ⟨cCp5, r5⟩ := codeAt_split r4 (n := 8) rfl
  obtain ⟨cLe5, r6⟩ := codeAt_split r5 (n := 18) rfl
  obtain ⟨cLd9b, r7⟩ := codeAt_split r6 (n := 3) rfl
  obtain ⟨cSub1, r8⟩ := codeAt_split r7 (n := 1) rfl
  obtain ⟨cSt10a, r9⟩ := codeAt_split r8 (n := 5) rfl
  obtain ⟨cLdLast, r10⟩ := codeAt_split r9 (n := 6) rfl
  obtain ⟨cSt10b, r11⟩ := codeAt_split r10 (n := 5) rfl
  obtain ⟨cLeLast, r12⟩ := codeAt_split r11 (n := 18) rfl
  obtain ⟨cSet6, r13⟩ := codeAt_split r12 (n := 6) rfl
  obtain ⟨cSetC0, r14⟩ := codeAt_split r13 (n := 5) rfl
  obtain ⟨cCp10, cSet11⟩ := codeAt_split r14 (n := 8) rfl
  set dh := distinctLogHeights fri.logBlowup shape
  intro fuel s hp ⟨hfri, ht7, ht8, ht9, hdist, hw32, ho32, hdh32⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, e1, run1⟩ := exec_emitLoadAbs (by decide) cLd9 fuel s hp trivial run
  obtain ⟨f2, s2, hf2, hs2, p2, ⟨hne0, e2⟩, run2⟩ := exec_emitBeqImm_fail hf cNz f1 s1 p1 trivial run1
  have hdhPos : 0 < dh.length := by
    by_contra h0
    have hlen0 : dh.length = 0 := by omega
    rw [e1, ht9, hlen0] at hne0
    exact hne0 rfl
  have hneFlat : shape.flatten ≠ [] := by
    intro hnil
    have hdhNil : dh = [] := by simp [dh, distinctLogHeights, hnil]
    rw [hdhNil] at hdhPos; cases hdhPos
  have hDhCons : ∃ rest, dh = logMaxHeight fri.logBlowup shape :: rest := by
    cases h : dh with
    | nil => rw [h] at hdhPos; cases hdhPos
    | cons hd tl =>
      have := distinctLogHeights_head_eq h
      subst this; exact ⟨tl, rfl⟩
  have hdh0 : dh[0]'hdhPos = logMaxHeight fri.logBlowup shape := by
    obtain ⟨rest, hcons⟩ := hDhCons; simp [hcons]
  have hdhLenLt : dh.length ≤ 33 := by
    have hpw := distinctLogHeights_pairwise fri.logBlowup shape
    have hgen : ∀ (B : Nat) (l : List Nat), l.Pairwise (· > ·) → (∀ x ∈ l, x < B) → l.length ≤ B := by
      intro B
      induction B with
      | zero =>
        intro l _ hlt
        cases l with
        | nil => exact Nat.le_refl 0
        | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
      | succ B ih =>
        intro l hpl hlt
        cases l with
        | nil => exact Nat.zero_le _
        | cons x xs =>
          rw [List.pairwise_cons] at hpl
          have hxs : ∀ y ∈ xs, y < B := fun y hy => by
            have h1 := hpl.1 y hy; have h2 := hlt x List.mem_cons_self; omega
          have := ih xs hpl.2 hxs
          simp; omega
    exact hgen 33 dh hpw fun x hx => by have := hdh32 x hx; omega
  obtain ⟨f3, s3, hf3, hs3, p3, ⟨hmwLe, fr3⟩, run3⟩ :=
    exec_emitAssertLeImm hf (by decide) (by decide) (by decide) (by decide) cAss cMW f2 s2 p2 trivial run2
  have hmw : maxWidth shape ≤ Hop3ProdRam.maxWidth := by
    rw [e2, e1, ht7] at hmwLe
    rwa [show (cell (maxWidth shape)).c0.toNat = maxWidth shape from
      gl_toNat_ofNat_of_lt (Nat.lt_trans hw32 gl_two32_lt_order)] at hmwLe
  obtain ⟨f4, s4, hf4, hs4, p4, ⟨hmoLe, fr4⟩, run4⟩ :=
    exec_emitAssertLeImm hf (by decide) (by decide) (by decide) (by decide) cAss cMO f3 s3 p3 trivial run3
  have hmo : maxOpeningsPerHeight fri.logBlowup shape ≤ Hop3ProdRam.maxOpen := by
    rw [fr3 _ (by decide), e2, e1, ht8] at hmoLe
    rwa [show (cell (maxOpeningsPerHeight fri.logBlowup shape)).c0.toNat =
      maxOpeningsPerHeight fri.logBlowup shape from
      gl_toNat_ofNat_of_lt (Nat.lt_trans ho32 gl_two32_lt_order)] at hmoLe
  obtain ⟨f5, s5, hf5, hs5, p5, m5, run5⟩ := exec_copyCell (by decide) (by decide) cCp5 f4 s4 p4 trivial run4
  have hLogMaxLe32 : logMaxHeight fri.logBlowup shape ≤ 32 := by
    obtain ⟨rest, hcons⟩ := hDhCons
    exact hdh32 _ (by rw [hcons]; exact List.mem_cons_self)
  have ht5_5 : s5.mem (t 5) = cell (logMaxHeight fri.logBlowup shape) := by
    rw [m5, memWrite_same, fr4 _ (by decide), fr3 _ (by decide), e2, e1]
    have h0 := hdist 0 hdhPos
    rw [Nat.add_zero, hdh0] at h0
    rw [h0]; rfl
  have hLogMaxNat : (s5.mem (t 5)).c0.toNat = logMaxHeight fri.logBlowup shape := by
    rw [ht5_5]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
  obtain ⟨f6, s6, hf6, hs6, p6, ⟨_, fr6⟩, run6⟩ :=
    exec_emitAssertLeAddr hf (by decide) (by decide) (by decide) (by decide) (by decide) cAss cLe5
      f5 s5 p5 (by dsimp only; rw [hLogMaxNat]; omega) run5
  obtain ⟨f7, s7, hf7, hs7, p7, e7, run7⟩ := exec_emitLoadAbs (by decide) cLd9b f6 s6 p6 trivial run6
  obtain ⟨f8, s8, hf8, hs8, p8, e8, run8⟩ := exec_subi 1 (codeAt_head cSub1) f7 s7 p7 trivial run7
  obtain ⟨f9, s9, hf9, hs9, p9, e9, run9⟩ := exec_emitStoreR0Abs (by decide) cSt10a f8 s8 p8 trivial run8
  have hsubLast : (Goldilocks.ofNat dh.length).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat (dh.length - 1) := by
    apply gl_eq_of_toNat_eq
    have hleN : (Goldilocks.ofNat 1).toNat ≤ (Goldilocks.ofNat dh.length).toNat := by
      rw [gl_toNat_ofNat_of_lt (by decide), gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]; omega
    rw [gl_sub_toNat_of_le hleN, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega),
      gl_toNat_ofNat_of_lt (by decide), gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]
  have ht10_9 : s9.mem (t 10) = cell (dh.length - 1) := by
    rw [e9, e8, e7]; dsimp only
    rw [memWrite_same, fr6 _ (by decide), m5, memWrite_ne (by decide),
      fr4 _ (by decide), fr3 _ (by decide), e2, e1, ht9]
    simp only [cell, GoldilocksExt5.embed, hsubLast]
  have hlastNat : (s9.mem (t 10)).c0.toNat = dh.length - 1 := by
    rw [ht10_9]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
  obtain ⟨f10, s10, hf10, hs10, p10, ⟨_, _, v10, m10, _, _⟩, run10⟩ :=
    exec_emitLoadIdx (by decide) cLdLast f9 s9 p9
      (by dsimp only; rw [hlastNat]; rw [gl_order_val]; unfold Hop3ProdRam.distH; omega) run9
  obtain ⟨f11, s11, hf11, hs11, p11, e11, run11⟩ := exec_emitStoreR0Abs (by decide) cSt10b f10 s10 p10 trivial run10
  set lastH := dh[dh.length - 1]'(by omega)
  have hlastLe32 : lastH ≤ 32 := hdh32 _ (List.getElem_mem _)
  have ht10_11 : s11.mem (t 10) = cell lastH := by
    rw [e11]; dsimp only
    rw [memWrite_same, v10, hlastNat, e9, e8, e7]; dsimp only
    rw [memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega),
      fr6 _ (by unfold Ram.ARG0 Ram.ARG1 Hop3ProdRam.distH; omega),
      m5, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega),
      fr4 _ (by unfold Ram.ARG0 Ram.ARG1 Hop3ProdRam.distH; omega),
      fr3 _ (by unfold Ram.ARG0 Ram.ARG1 Hop3ProdRam.distH; omega),
      e2, e1, Nat.add_comm (dh.length - 1) Hop3ProdRam.distH, hdist (dh.length - 1) (by omega)]; rfl
  have hlastHNat : (s11.mem (t 10)).c0.toNat = lastH := by
    rw [ht10_11]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
  obtain ⟨f12, s12, hf12, hs12, p12, ⟨hfinLeLast, fr12⟩, run12⟩ :=
    exec_emitAssertLeAddr hf (by decide) (by decide) (by decide) (by decide) (by decide) cAss cLeLast
      f11 s11 p11 (by dsimp only; rw [hlastHNat]; omega) run11
  have hfinAll : ∀ m ∈ shape.flatten, fri.logFinalHeight ≤ m.logDegree + fri.logBlowup := by
    have hlogFin11 : s11.mem Hop3ProdRam.pLogFinH = cell fri.logFinalHeight := by
      rw [e11]; dsimp only
      rw [memWrite_ne (by decide), m10, e9]; dsimp only
      rw [memWrite_ne (by decide), e8, e7,
        fr6 _ (by decide), m5, memWrite_ne (by decide), fr4 _ (by decide), fr3 _ (by decide),
        e2, e1, hfri.2.2.2.2.2.2.1, FriParams.logFinalHeight, Nat.add_comm]
    rw [hlogFin11, hlastHNat] at hfinLeLast
    have hfinNat : (cell fri.logFinalHeight).c0.toNat = fri.logFinalHeight :=
      gl_toNat_ofNat_of_lt (by have := hfri.2.2.2.2.2.2.2.2.2.2.2.1; rw [FriParams.logFinalHeight, gl_order_val]; omega)
    rw [hfinNat] at hfinLeLast
    intro m hm
    have hmem : m.logDegree + fri.logBlowup ∈ dh := mem_distinctLogHeights.mpr ⟨m, hm, rfl⟩
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
    have hle : lastH ≤ dh[idx] := by
      by_cases hlast : idx = dh.length - 1
      · subst hlast; exact Nat.le_refl _
      · have hpw : dh.Pairwise (· > ·) := distinctLogHeights_pairwise fri.logBlowup shape
        have hgt := (List.pairwise_iff_getElem.mp hpw) idx (dh.length - 1) hidx (by omega) (by omega)
        exact Nat.le_of_lt hgt
    rw [← heq]; exact Nat.le_trans hfinLeLast hle
  obtain ⟨f13, s13, hf13, hs13, p13, ⟨m13, r0_13⟩, run13⟩ := exec_setCell (by decide) cSet6 f12 s12 p12 trivial run12
  obtain ⟨f14, s14, hf14, hs14, p14, e14, run14⟩ := exec_emitStoreR0Abs (by decide) cSetC0 f13 s13 p13 trivial run13
  obtain ⟨f15, s15, hf15, hs15, p15, m15, run15⟩ := exec_copyCell (by decide) (by decide) cCp10 f14 s14 p14 trivial run14
  obtain ⟨f16, s16, hf16, hs16, p16, ⟨m16, _⟩, run16⟩ := exec_setCell (by decide) cSet11 f15 s15 p15 trivial run15
  have ht5_14 : s14.mem (t 5) = cell (logMaxHeight fri.logBlowup shape) := by
    rw [e14]; dsimp only
    rw [memWrite_ne (by decide), m13, memWrite_ne (by decide), fr12 _ (by decide), e11]; dsimp only
    rw [memWrite_ne (by decide), m10, e9]; dsimp only
    rw [memWrite_ne (by decide), e8, e7, fr6 _ (by decide), ht5_5]
  refine ⟨f16, s16, by omega, by omega, p16,
    ⟨hneFlat, hfinAll, hmw, hmo, ?_, ?_, ?_, ?_, ?_, ?_⟩, run16⟩
  · rw [m16, memWrite_ne (by decide), m15, memWrite_ne (by decide), ht5_14]
  · rw [m16, memWrite_ne (by decide), m15, memWrite_ne (by decide), e14]; dsimp only
    rw [memWrite_ne (by decide), m13, memWrite_same]
  · rw [m16, memWrite_ne (by decide), m15, memWrite_ne (by decide), e14]; dsimp only
    rw [memWrite_same, r0_13]
  · rw [m16, memWrite_ne (by decide), m15, memWrite_same, ht5_14]; rfl
  · rw [m16, memWrite_same]
  · intro a ⟨h0, h1, h5, h6, h10, h11, hC⟩
    rw [m16, memWrite_ne h11, m15, memWrite_ne h10, e14]; dsimp only
    rw [memWrite_ne hC, m13, memWrite_ne h6, fr12 a ⟨h0, h1⟩, e11]; dsimp only
    rw [memWrite_ne h10, m10, e9]; dsimp only
    rw [memWrite_ne h10, e8, e7, fr6 a ⟨h0, h1⟩, m5, memWrite_ne h5, fr4 a ⟨h0, h1⟩, fr3 a ⟨h0, h1⟩, e2, e1]

private theorem exec_fsLoop {fri : FriParams} {shape : ClaimShape}
    (hf : FailTrap prog 24868)
    (cAss : CodeAt prog 20926 (emitSubAssertU32Lt 24868))
    (cLt : CodeAt prog 17823 (emitSubH3U32LtBool 17823))
    (cFs : CodeAt prog 13116 fsLoopCode) :
    ExecLeadsP prog pubIo memSize tape 13116 13379
      (fun s =>
        let dh := distinctLogHeights fri.logBlowup shape
        Hop3FriRamInv s.mem fri ∧
        shape.flatten ≠ [] ∧
        (∀ m ∈ shape.flatten, fri.logFinalHeight ≤ m.logDegree + fri.logBlowup) ∧
        (∀ h ∈ dh, h ≤ 32) ∧
        s.mem (t 5) = cell (logMaxHeight fri.logBlowup shape) ∧
        s.mem (t 6) = cell 0 ∧
        s.mem (t 9) = cell dh.length ∧
        s.mem (t 10) = cell (logMaxHeight fri.logBlowup shape) ∧
        s.mem (t 11) = cell 1 ∧
        s.mem Hop3ProdRam.friCum = cell 0 ∧
        (∀ (i : Nat) (hi : i < dh.length), s.mem (Hop3ProdRam.distH + i) = cell dh[i]))
      (fun s u =>
        let ar := scheduleOfShape fri shape
        ar.length ≤ Hop3ProdRam.maxFriRounds ∧
        u.mem (t 6) = cell ar.length ∧
        (∀ (i : Nat) (hi : i < ar.length), u.mem (Hop3ProdRam.friArities + i) = cell ar[i]) ∧
        (∀ i ≤ ar.length, u.mem (Hop3ProdRam.friCum + i) = cell (cumLogArity ar i)) ∧
        MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
          a ≠ t 6 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧ a ≠ t 12 ∧ a ≠ t 13 ∧
          ¬ (Hop3ProdRam.friArities ≤ a ∧ a < Hop3ProdRam.friArities + Hop3ProdRam.maxFriRounds) ∧
          ¬ (Hop3ProdRam.friCum ≤ a ∧ a < Hop3ProdRam.friCum + Hop3ProdRam.maxFriRounds + 1)) s.mem u.mem) := by
  have hsp : fsLoopCode =
      emitLtBoolBranch Hop3ProdRam.pLogFinH (t 10) 13379 ++
      (emitAssertLtImm 20926 (t 6) Hop3ProdRam.maxFriRounds ++
       (emitSubCells (t 10) Hop3ProdRam.pLogFinH (t 12) ++
        (emitLtBoolBranch Hop3ProdRam.pMla (t 12) 13200 ++
         (emitCopyCell Hop3ProdRam.pMla (t 12) ++
          (emitLtBoolBranch (t 11) (t 9) 13272 ++
           (emitLoadIdxSub Hop3ProdRam.distH (t 11) (t 10) (t 13) ++
            (emitLtBoolBranch (t 13) (t 12) 13272 ++
             (emitCopyCell (t 13) (t 12) ++
              (emitStoreR0IdxFrom Hop3ProdRam.friArities (t 6) (t 12) ++
               (emitSubCells (t 10) (t 12) (t 10) ++
                (emitLoadIdxAdd Hop3ProdRam.friCum (t 6) (t 12) (t 13) ++
                 (emitIncCell (t 6) ++
                  (emitStoreR0IdxFrom Hop3ProdRam.friCum (t 6) (t 13) ++
                   (emitLtBoolBranch (t 11) (t 9) 13116 ++
                    (emitLoadIdx Hop3ProdRam.distH (t 11) ++
                     ([insMovFromR0 2] ++
                      (emitLoadAbs (t 10) ++
                       ([insBne 2 13116] ++
                        (emitIncCell (t 11) ++ [insJmp 13116]))))))))))))))))))) := by
    simp [fsLoopCode, List.append_assoc]
  rw [hsp] at cFs
  obtain ⟨cGuard, r1⟩ := codeAt_split cFs (n := 24) rfl
  obtain ⟨cCap, r2⟩ := codeAt_split r1 (n := 15) rfl
  obtain ⟨cToTgt, r3⟩ := codeAt_split r2 (n := 13) rfl
  obtain ⟨cLtMla, r4⟩ := codeAt_split r3 (n := 24) rfl
  obtain ⟨cCpMla, r5⟩ := codeAt_split r4 (n := 8) rfl
  obtain ⟨cLtPend, r6⟩ := codeAt_split r5 (n := 24) rfl
  obtain ⟨cToNxt, r7⟩ := codeAt_split r6 (n := 16) rfl
  obtain ⟨cLtNxt, r8⟩ := codeAt_split r7 (n := 24) rfl
  obtain ⟨cCpNxt, r9⟩ := codeAt_split r8 (n := 8) rfl
  obtain ⟨cStAr, r10⟩ := codeAt_split r9 (n := 12) rfl
  obtain ⟨cSubH, r11⟩ := codeAt_split r10 (n := 13) rfl
  obtain ⟨cAddC, r12⟩ := codeAt_split r11 (n := 16) rfl
  obtain ⟨cIncR, r13⟩ := codeAt_split r12 (n := 9) rfl
  obtain ⟨cStC, r14⟩ := codeAt_split r13 (n := 12) rfl
  obtain ⟨cLtP2, r15⟩ := codeAt_split r14 (n := 24) rfl
  obtain ⟨cLdD, r16⟩ := codeAt_split r15 (n := 6) rfl
  obtain ⟨cMv2, r17⟩ := codeAt_split r16 (n := 1) rfl
  obtain ⟨cLdH, r18⟩ := codeAt_split r17 (n := 3) rfl
  obtain ⟨cBne, r19⟩ := codeAt_split r18 (n := 1) rfl
  obtain ⟨cIncP, cJmp⟩ := codeAt_split r19 (n := 9) rfl
  set dh := distinctLogHeights fri.logBlowup shape
  set arFull := scheduleOfShape fri shape
  have hDropHead : ∀ (l : List Nat) (k : Nat), (l.drop k).head? = l[k]? := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons a as ih =>
      intro k
      cases k with
      | zero => simp
      | succ k => simp [ih k]
  have hDropTail : ∀ (l : List Nat) (k : Nat), (l.drop k).tail = l.drop (k + 1) := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons a as ih =>
      intro k
      cases k with
      | zero => simp
      | succ k => simp [ih k]
  have hCumPrefix : ∀ (pref : List Nat) (a i : Nat), i ≤ pref.length →
      cumLogArity (pref ++ [a]) i = cumLogArity pref i := by
    intro pref a i hi
    simp only [cumLogArity, List.take_append_of_le_length hi]
  have hCumNext : ∀ (pref : List Nat) (a : Nat),
      cumLogArity (pref ++ [a]) (pref.length + 1) = cumLogArity pref pref.length + a := by
    intro pref a
    rw [cumLogArity_succ (pref ++ [a]) (by simp), hCumPrefix pref a pref.length (Nat.le_refl _)]
    simp
  have hLoop : ∀ (fuelH curH pendIdx : Nat) (pref : List Nat),
      curH - fri.logFinalHeight ≤ fuelH →
      curH ≤ 32 →
      dh.length ≤ 33 →
      pendIdx ≤ dh.length →
      pref.length ≤ Hop3ProdRam.maxFriRounds →
      (∀ x ∈ dh.drop pendIdx, x < curH) →
      pref ++ foldScheduleFrom fri.logFinalHeight fri.maxLogArity (curH - fri.logFinalHeight) curH (dh.drop pendIdx) = arFull →
      ExecLeadsP prog pubIo memSize tape 13116 13379
        (fun s =>
          Hop3FriRamInv s.mem fri ∧
          s.mem (t 6) = cell pref.length ∧
          s.mem (t 9) = cell dh.length ∧
          s.mem (t 10) = cell curH ∧
          s.mem (t 11) = cell pendIdx ∧
          (∀ (i : Nat) (hi : i < dh.length), s.mem (Hop3ProdRam.distH + i) = cell dh[i]) ∧
          (∀ (i : Nat) (hi : i < pref.length), s.mem (Hop3ProdRam.friArities + i) = cell pref[i]) ∧
          (∀ i ≤ pref.length, s.mem (Hop3ProdRam.friCum + i) = cell (cumLogArity pref i)))
        (fun s u =>
          arFull.length ≤ Hop3ProdRam.maxFriRounds ∧
          u.mem (t 6) = cell arFull.length ∧
          (∀ (i : Nat) (hi : i < arFull.length), u.mem (Hop3ProdRam.friArities + i) = cell arFull[i]) ∧
          (∀ i ≤ arFull.length, u.mem (Hop3ProdRam.friCum + i) = cell (cumLogArity arFull i)) ∧
          MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧
            a ≠ t 6 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧ a ≠ t 12 ∧ a ≠ t 13 ∧
            ¬ (Hop3ProdRam.friArities ≤ a ∧ a < Hop3ProdRam.friArities + Hop3ProdRam.maxFriRounds) ∧
            ¬ (Hop3ProdRam.friCum ≤ a ∧ a < Hop3ProdRam.friCum + Hop3ProdRam.maxFriRounds + 1)) s.mem u.mem) := by
    intro fuelH
    induction fuelH with
    | zero =>
      intro curH pendIdx pref hfuelH hcur32 _ _ hprefCap _ hpref fuel s hp ⟨hfri, ht6, _, ht10, _, _, har, hcum⟩ run
      have hleFin : curH ≤ fri.logFinalHeight := by omega
      have hfin32 : fri.logFinalHeight ≤ 32 := by
        rw [FriParams.logFinalHeight, Nat.add_comm]; exact hfri.2.2.2.2.2.2.2.2.2.2.2.1
      have hArEq : arFull = pref := by
        rw [← hpref, show curH - fri.logFinalHeight = 0 by omega, foldScheduleFrom, List.append_nil]
      obtain ⟨f1, s1, hf1, hs1, p1, fr1, run1⟩ :=
        exec_ltBoolBranch (a := fri.logFinalHeight) (b := curH) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by omega) (by omega) cLt cGuard fuel s hp
          ⟨by rw [hfri.2.2.2.2.2.2.1, FriParams.logFinalHeight, Nat.add_comm], ht10⟩ run
      rw [ite_eq_right (by omega)] at p1
      refine ⟨f1, s1, by omega, by omega, p1, ⟨by rw [hArEq]; exact hprefCap, ?_, ?_, ?_, ?_⟩, run1⟩
      · rw [fr1 _ (by decide), ht6, hArEq]
      · intro i hi
        rw [fr1 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 Hop3ProdRam.friArities; omega)]
        simp only [hArEq] at hi ⊢; exact har i hi
      · intro i hi
        rw [fr1 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 Hop3ProdRam.friCum; omega)]
        simp only [hArEq] at hi ⊢; exact hcum i hi
      · exact memAgreeOn_mono (fun a ha => ⟨ha.1, ha.2.1, ha.2.2.1⟩) fr1
    | succ fuelH ih =>
      intro curH pendIdx pref hfuelH hcur32 hdh33 hpendLe hprefCap hbelow hpref fuel s hp
        ⟨hfri, ht6, ht9, ht10, ht11, hdist, har, hcum⟩ run
      have hfin32 : fri.logFinalHeight ≤ 32 := by
        rw [FriParams.logFinalHeight, Nat.add_comm]; exact hfri.2.2.2.2.2.2.2.2.2.2.2.1
      have hmlaPos : 0 < fri.maxLogArity := by have := hfri.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      have hmla4 : fri.maxLogArity ≤ 4 := hfri.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hlogFinM : s.mem Hop3ProdRam.pLogFinH = cell fri.logFinalHeight := by
        rw [hfri.2.2.2.2.2.2.1, FriParams.logFinalHeight, Nat.add_comm]
      obtain ⟨f1, s1, hf1, hs1, p1, fr1, run1⟩ :=
        exec_ltBoolBranch (a := fri.logFinalHeight) (b := curH) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by omega) (by omega) cLt cGuard fuel s hp ⟨hlogFinM, ht10⟩ run
      by_cases hdone : curH ≤ fri.logFinalHeight
      · rw [ite_eq_right (by omega)] at p1
        have hArEq : arFull = pref := by
          rw [← hpref, show curH - fri.logFinalHeight = 0 by omega, foldScheduleFrom, List.append_nil]
        refine ⟨f1, s1, by omega, by omega, p1, ⟨by rw [hArEq]; exact hprefCap, ?_, ?_, ?_, ?_⟩, run1⟩
        · rw [fr1 _ (by decide), ht6, hArEq]
        · intro i hi
          rw [fr1 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 Hop3ProdRam.friArities; omega)]
          simp only [hArEq] at hi ⊢; exact har i hi
        · intro i hi
          rw [fr1 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 Hop3ProdRam.friCum; omega)]
          simp only [hArEq] at hi ⊢; exact hcum i hi
        · exact memAgreeOn_mono (fun a ha => ⟨ha.1, ha.2.1, ha.2.2.1⟩) fr1
      · rw [ite_eq_left (by omega)] at p1
        obtain ⟨f2, s2, hf2, hs2, p2, ⟨hrLt, fr2⟩, run2⟩ :=
          exec_emitAssertLtImm hf (by decide) (by decide) (by decide) (by decide) cAss cCap f1 s1 p1 trivial run1
        have hprefLt : pref.length < Hop3ProdRam.maxFriRounds := by
          rw [fr1 _ (by decide), ht6] at hrLt
          rwa [show (cell pref.length).c0.toNat = pref.length from
            gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Hop3ProdRam.maxFriRounds at *; omega)] at hrLt
        have hFr12 : MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0) s.mem s2.mem :=
          memAgreeOn_trans fr1 (memAgreeOn_mono (fun _ ha => ⟨ha.1, ha.2.1⟩) fr2)
        set toTgt := curH - fri.logFinalHeight
        obtain ⟨f3, s3, hf3, hs3, p3, m3, run3⟩ :=
          exec_subCells (a := curH) (b := fri.logFinalHeight) (by decide) (by decide) (by decide)
            (by omega) (by rw [gl_order_val]; omega) cToTgt f2 s2 p2
            ⟨(hFr12 _ (by decide)).trans ht10, (hFr12 _ (by decide)).trans hlogFinM⟩ run2
        obtain ⟨f4, s4, hf4, hs4, p4, fr4, run4⟩ :=
          exec_ltBoolBranch (a := fri.maxLogArity) (b := toTgt) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by omega) (by omega) cLt cLtMla f3 s3 p3
            ⟨by rw [m3, memWrite_ne (by decide), hFr12 _ (by decide), hfri.2.2.1],
             by rw [m3, memWrite_same]⟩ run3
        -- Merge `v1 = min toTgt mla` at `13200` (`p4_fs_chk_pend`):
        set v1 := min toTgt fri.maxLogArity
        have hMerge1 : ∃ f5 s5, f5 ≤ f4 ∧ s4.step ≤ s5.step ∧ s5.pc = 13200 ∧
            s5.mem (t 12) = cell v1 ∧
            MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧ a ≠ t 12) s.mem s5.mem ∧
            runMicroVmFuel prog pubIo memSize tape f5 s5 = some true := by
          by_cases hlt : fri.maxLogArity < toTgt
          · rw [ite_eq_left hlt] at p4
            obtain ⟨f5, s5, hf5, hs5, p5, m5, run5⟩ := exec_copyCell (by decide) (by decide) cCpMla f4 s4 p4 trivial run4
            refine ⟨f5, s5, Nat.le_of_lt hf5, Nat.le_of_lt hs5, p5, ?_, fun a ⟨h0, h1, h2, h12⟩ => ?_, run5⟩
            · rw [m5, memWrite_same, fr4 _ (by decide), m3, memWrite_ne (by decide), hFr12 _ (by decide),
                hfri.2.2.1, show v1 = fri.maxLogArity by omega]; rfl
            · rw [m5, memWrite_ne h12, fr4 a ⟨h0, h1, h2⟩, m3, memWrite_ne h12, hFr12 a ⟨h0, h1, h2⟩]
          · rw [ite_eq_right hlt] at p4
            refine ⟨f4, s4, Nat.le_refl _, Nat.le_refl _, p4, ?_, fun a ⟨h0, h1, h2, h12⟩ => ?_, run4⟩
            · rw [fr4 _ (by decide), m3, memWrite_same, show v1 = toTgt by omega]
            · rw [fr4 a ⟨h0, h1, h2⟩, m3, memWrite_ne h12, hFr12 a ⟨h0, h1, h2⟩]
        obtain ⟨f5, s5, hf5, hs5, p5, ht12_5, fr5, run5⟩ := hMerge1
        -- Check `pendIdx < dh.length` and merge `a = logArityForRound ...` at `13272` (`p4_fs_step`):
        set a := logArityForRound curH (dh.drop pendIdx).head? fri.logFinalHeight fri.maxLogArity
        have hMerge2 : ∃ f9 s9, f9 < f5 ∧ s5.step < s9.step ∧ s9.pc = 13272 ∧
            s9.mem (t 12) = cell a ∧
            MemAgreeOn (fun x => x ≠ Ram.ARG0 ∧ x ≠ Ram.ARG1 ∧ x ≠ Ram.RET0 ∧ x ≠ t 12 ∧ x ≠ t 13) s.mem s9.mem ∧
            runMicroVmFuel prog pubIo memSize tape f9 s9 = some true := by
          obtain ⟨f6, s6, hf6, hs6, p6, fr6, run6⟩ :=
            exec_ltBoolBranch (a := pendIdx) (b := dh.length) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by omega) (by omega) cLt cLtPend f5 s5 p5
              ⟨(fr5 _ (by decide)).trans ht11, (fr5 _ (by decide)).trans ht9⟩ run5
          by_cases hpLt : pendIdx < dh.length
          · rw [ite_eq_left hpLt] at p6
            have hHead : (dh.drop pendIdx).head? = some dh[pendIdx] := by
              rw [hDropHead, List.getElem?_eq_getElem hpLt]
            have hNextLt : dh[pendIdx] < curH := hbelow _ (List.mem_of_mem_head? hHead)
            have hFr6 : MemAgreeOn (fun x => x ≠ Ram.ARG0 ∧ x ≠ Ram.ARG1 ∧ x ≠ Ram.RET0 ∧ x ≠ t 12) s.mem s6.mem :=
              memAgreeOn_trans fr5 (memAgreeOn_mono (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩) fr6)
            obtain ⟨f7, s7, hf7, hs7, p7, m7, run7⟩ :=
              exec_loadIdxSub (idx := pendIdx) (v := dh[pendIdx]) (aVal := curH)
                (by decide) (by decide) (by decide) (by rw [gl_order_val]; unfold Hop3ProdRam.distH; omega)
                (Nat.le_of_lt hNextLt) (by rw [gl_order_val]; omega) cToNxt f6 s6 p6
                ⟨(hFr6 _ (by decide)).trans ht11,
                 by rw [hFr6 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega),
                   Nat.add_comm pendIdx Hop3ProdRam.distH, hdist pendIdx hpLt],
                 (hFr6 _ (by decide)).trans ht10⟩ run6
            set toNxt := curH - dh[pendIdx]
            have haEq : a = min v1 toNxt := by
              simp only [a, logArityForRound, hHead, v1, toTgt, toNxt]; omega
            obtain ⟨f8, s8, hf8, hs8, p8, fr8, run8⟩ :=
              exec_ltBoolBranch (a := toNxt) (b := v1) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by omega) (by omega) cLt cLtNxt f7 s7 p7
                ⟨by rw [m7, memWrite_same],
                 by rw [m7, memWrite_ne (by decide), fr6 _ (by decide), ht12_5]⟩ run7
            by_cases hlt2 : toNxt < v1
            · rw [ite_eq_left hlt2] at p8
              obtain ⟨f9, s9, hf9, hs9, p9, m9, run9⟩ := exec_copyCell (by decide) (by decide) cCpNxt f8 s8 p8 trivial run8
              refine ⟨f9, s9, by omega, by omega, p9, ?_, fun x ⟨h0, h1, h2, h12, h13⟩ => ?_, run9⟩
              · rw [m9, memWrite_same, fr8 _ (by decide), m7, memWrite_same, haEq, Nat.min_eq_right (Nat.le_of_lt hlt2)]; rfl
              · rw [m9, memWrite_ne h12, fr8 x ⟨h0, h1, h2⟩, m7, memWrite_ne h13, hFr6 x ⟨h0, h1, h2, h12⟩]
            · rw [ite_eq_right hlt2] at p8
              refine ⟨f8, s8, by omega, by omega, p8, ?_, fun x ⟨h0, h1, h2, h12, h13⟩ => ?_, run8⟩
              · rw [fr8 _ (by decide), m7, memWrite_ne (by decide), fr6 _ (by decide), ht12_5, haEq, Nat.min_eq_left (by omega)]
              · rw [fr8 x ⟨h0, h1, h2⟩, m7, memWrite_ne h13, hFr6 x ⟨h0, h1, h2, h12⟩]
          · rw [ite_eq_right hpLt] at p6
            have hHead : (dh.drop pendIdx).head? = none := by
              rw [hDropHead, List.getElem?_eq_none (by omega)]
            have haEq : a = v1 := by simp only [a, logArityForRound, hHead, v1, toTgt]
            refine ⟨f6, s6, hf6, hs6, p6, ?_, fun x ⟨h0, h1, h2, h12, _⟩ => ?_, run6⟩
            · rw [fr6 _ (by decide), ht12_5, haEq]
            · rw [fr6 x ⟨h0, h1, h2⟩, fr5 x ⟨h0, h1, h2, h12⟩]
        obtain ⟨f9, s9, hf9, hs9, p9, ht12_9, fr9, run9⟩ := hMerge2
        have haPos : 0 < a := logArityForRound_pos (by omega) hmlaPos fun next hnext =>
          hbelow next (List.mem_of_mem_head? hnext)
        have haTgt : a ≤ curH - fri.logFinalHeight :=
          logArityForRound_le_toTarget curH (dh.drop pendIdx).head? fri.logFinalHeight fri.maxLogArity
        have haLeCur : a ≤ curH := by omega
        -- Execute `13272 p4_fs_step`: write `FRI_ARITIES[r]`, `curH -= a`, `FRI_CUM[r+1]`, `r += 1`
        have hr9 : s9.mem (t 6) = cell pref.length := (fr9 _ (by decide)).trans ht6
        have hrNat : (s9.mem (t 6)).c0.toNat = pref.length := by
          rw [hr9]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Hop3ProdRam.maxFriRounds at *; omega)
        obtain ⟨f10, s10, hf10, hs10, p10, ⟨_, m10, _⟩, run10⟩ :=
          exec_emitStoreR0IdxFrom (by decide) (by decide) cStAr f9 s9 p9
            (by dsimp only; rw [hrNat]; rw [gl_order_val]; unfold Hop3ProdRam.friArities Hop3ProdRam.maxFriRounds at *; omega) run9
        obtain ⟨f11, s11, hf11, hs11, p11, m11, run11⟩ :=
          exec_subCells (a := curH) (b := a) (by decide) (by decide) (by decide) haLeCur (by rw [gl_order_val]; omega)
            cSubH f10 s10 p10
            ⟨by rw [m10, memWrite_ne (by rw [hrNat]; unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
               fr9 _ (by decide), ht10],
             by rw [m10, memWrite_ne (by rw [hrNat]; unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
               ht12_9]⟩ run10
        have hCumPrev11 : s11.mem (pref.length + Hop3ProdRam.friCum) = cell (cumLogArity pref pref.length) := by
          rw [m11, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
            m10, hrNat, memWrite_ne (by unfold Hop3ProdRam.friArities Hop3ProdRam.friCum Hop3ProdRam.maxFriRounds at *; omega),
            fr9 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
            Nat.add_comm pref.length Hop3ProdRam.friCum, hcum pref.length (Nat.le_refl _)]
        obtain ⟨f12, s12, hf12, hs12, p12, m12, run12⟩ :=
          exec_loadIdxAdd (idx := pref.length) (v := cumLogArity pref pref.length) (addVal := a)
            (by decide) (by decide) (by decide)
            (by rw [gl_order_val]; unfold Hop3ProdRam.friCum Hop3ProdRam.maxFriRounds at *; omega) cAddC f11 s11 p11
            ⟨by rw [m11, memWrite_ne (by decide), m10, hrNat,
               memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega), hr9],
             hCumPrev11,
             by rw [m11, memWrite_ne (by decide), m10, hrNat,
               memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega), ht12_9]⟩ run11
        have hr12 : s12.mem (t 6) = cell pref.length := by
          rw [m12, memWrite_ne (by decide), m11, memWrite_ne (by decide), m10, hrNat,
            memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega), hr9]
        obtain ⟨f13, s13, hf13, hs13, p13, m13, run13⟩ := exec_incCell (by decide) cIncR f12 s12 p12 hr12 run12
        have hr13Nat : (s13.mem (t 6)).c0.toNat = pref.length + 1 := by
          rw [m13, memWrite_same]
          exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Hop3ProdRam.maxFriRounds at *; omega)
        obtain ⟨f14, s14, hf14, hs14, p14, ⟨_, m14, _⟩, run14⟩ :=
          exec_emitStoreR0IdxFrom (by decide) (by decide) cStC f13 s13 p13
            (by dsimp only; rw [hr13Nat]; rw [gl_order_val]; unfold Hop3ProdRam.friCum Hop3ProdRam.maxFriRounds at *; omega) run13
        -- Advance `pendIdx` if `pendIdx < dh.length ∧ dh[pendIdx] = curH - a`, then jump to `13116`:
        set pendIdx' := if h : pendIdx < dh.length then (if dh[pendIdx] = curH - a then pendIdx + 1 else pendIdx) else pendIdx
        have hStepPend : ∃ f18 s18, f18 < f14 ∧ s14.step < s18.step ∧ s18.pc = 13116 ∧
            s18.mem (t 11) = cell pendIdx' ∧
            MemAgreeOn (fun x => x ≠ Ram.ARG0 ∧ x ≠ Ram.ARG1 ∧ x ≠ Ram.RET0 ∧ x ≠ t 11) s14.mem s18.mem ∧
            runMicroVmFuel prog pubIo memSize tape f18 s18 = some true := by
          have hUp14 (x : Nat) (hx6 : x ≠ t 6) (hx10 : x ≠ t 10) (hx13 : x ≠ t 13)
              (hxAr : x ≠ pref.length + Hop3ProdRam.friArities)
              (hxCu : x ≠ pref.length + 1 + Hop3ProdRam.friCum) : s14.mem x = s9.mem x := by
            rw [m14, hr13Nat, memWrite_ne hxCu, m13, memWrite_ne hx6, m12, memWrite_ne hx13,
              m11, memWrite_ne hx10, m10, hrNat, memWrite_ne hxAr]
          have ht11_14 : s14.mem (t 11) = cell pendIdx := by
            rw [hUp14 _ (by decide) (by decide) (by decide)
              (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega)
              (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
              fr9 _ (by decide), ht11]
          have ht9_14 : s14.mem (t 9) = cell dh.length := by
            rw [hUp14 _ (by decide) (by decide) (by decide)
              (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega)
              (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
              fr9 _ (by decide), ht9]
          obtain ⟨f15, s15, hf15, hs15, p15, fr15, run15⟩ :=
            exec_ltBoolBranch (a := pendIdx) (b := dh.length) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by omega) (by omega) cLt cLtP2 f14 s14 p14 ⟨ht11_14, ht9_14⟩ run14
          by_cases hpLt : pendIdx < dh.length
          · rw [ite_eq_left hpLt] at p15
            have hpNat15 : (s15.mem (t 11)).c0.toNat = pendIdx := by
              rw [fr15 _ (by decide), ht11_14]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
            obtain ⟨f16, s16, hf16, hs16, p16, ⟨_, _, v16, m16, _, _⟩, run16⟩ :=
              exec_emitLoadIdx (by decide) cLdD f15 s15 p15
                (by dsimp only; rw [hpNat15]; rw [gl_order_val]; unfold Hop3ProdRam.distH; omega) run15
            obtain ⟨f17, s17, hf17, hs17, p17, e17, run17⟩ := exec_movFromR0 2 (by decide) (codeAt_head cMv2) f16 s16 p16 trivial run16
            obtain ⟨f18, s18, hf18, hs18, p18, e18, run18⟩ := exec_emitLoadAbs (by decide) cLdH f17 s17 p17 trivial run17
            have hD16 : s15.mem (pendIdx + Hop3ProdRam.distH) = cell dh[pendIdx] := by
              rw [fr15 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 Hop3ProdRam.distH; omega),
                hUp14 _ (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega)
                  (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega)
                  (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega)
                  (by unfold Hop3ProdRam.distH Hop3ProdRam.friArities; omega)
                  (by unfold Hop3ProdRam.distH Hop3ProdRam.friCum; omega),
                fr9 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH; omega),
                Nat.add_comm pendIdx Hop3ProdRam.distH, hdist pendIdx hpLt]
            have hH14 : s14.mem (t 10) = cell (curH - a) := by
              rw [m14, hr13Nat, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
                m13, memWrite_ne (by decide), m12, memWrite_ne (by decide), m11, memWrite_same]
            have hH15 : s15.mem (t 10) = cell (curH - a) := (fr15 (t 10) (by decide)).trans hH14
            have hs18_eq : s18.r0 = Goldilocks.ofNat (curH - a) ∧
                s18.getReg 2 = Goldilocks.ofNat dh[pendIdx] ∧ s18.mem = s15.mem := by
              rw [e18, e17]; simp only [VmState.setReg, VmState.getReg, m16, hH15, v16, hpNat15, hD16]
              exact ⟨rfl, rfl, trivial⟩
            obtain ⟨f19, s19, hf19, hs19, run19, br19⟩ := exec_bne_split (rs := 2) (by decide) (by decide) (codeAt_head cBne) p18 run18
            have hNextLt32 : dh[pendIdx] < Goldilocks.order := by
              have hHead : (dh.drop pendIdx).head? = some dh[pendIdx] := by
                rw [hDropHead, List.getElem?_eq_getElem hpLt]
              have := hbelow _ (List.mem_of_mem_head? hHead)
              rw [gl_order_val]; omega
            rcases br19 with ⟨hne, e19⟩ | ⟨heq, e19⟩
            · rw [hs18_eq.1, hs18_eq.2.1] at hne
              have hneN : dh[pendIdx] ≠ curH - a := fun h => hne (by rw [h])
              have hpEq : pendIdx' = pendIdx := by simp [pendIdx', hpLt, hneN]
              refine ⟨f19, s19, by omega, by omega, by rw [e19], ?_, fun x hx => ?_, run19⟩
              · rw [e19, hs18_eq.2.2, fr15 _ (by decide), ht11_14, hpEq]
              · rw [e19, hs18_eq.2.2, fr15 x ⟨hx.1, hx.2.1, hx.2.2.1⟩]
            · rw [hs18_eq.1, hs18_eq.2.1] at heq
              have heqN : dh[pendIdx] = curH - a := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) hNextLt32 heq).symm
              have hpEq : pendIdx' = pendIdx + 1 := by simp [pendIdx', hpLt, heqN]
              obtain ⟨f20, s20, hf20, hs20, p20, m20, run20⟩ :=
                exec_incCell (by decide) cIncP f19 s19 (by rw [e19])
                  (by dsimp only; rw [e19, hs18_eq.2.2, fr15 (t 11) (by decide), ht11_14]) run19
              obtain ⟨f21, s21, hf21, hs21, p21, e21, run21⟩ := exec_jmp (by decide) (codeAt_head cJmp) f20 s20 p20 trivial run20
              refine ⟨f21, s21, by omega, by omega, p21, ?_, fun x hx => ?_, run21⟩
              · rw [e21, m20, memWrite_same, hpEq]
              · rw [e21, m20, memWrite_ne hx.2.2.2, e19, hs18_eq.2.2, fr15 x ⟨hx.1, hx.2.1, hx.2.2.1⟩]
          · rw [ite_eq_right hpLt] at p15
            have hpEq : pendIdx' = pendIdx := by simp [pendIdx', hpLt]
            refine ⟨f15, s15, hf15, hs15, p15, ?_, memAgreeOn_mono (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩) fr15, run15⟩
            rw [fr15 _ (by decide), ht11_14, hpEq]
        obtain ⟨f18, s18, hf18, hs18, p18, ht11_18, fr18, run18⟩ := hStepPend
        -- Assemble frame `s.mem → s18.mem` and loop invariants for `ih`!
        have hFr18 : MemAgreeOn (fun x => x ≠ Ram.ARG0 ∧ x ≠ Ram.ARG1 ∧ x ≠ Ram.RET0 ∧
            x ≠ t 6 ∧ x ≠ t 10 ∧ x ≠ t 11 ∧ x ≠ t 12 ∧ x ≠ t 13 ∧
            ¬ (Hop3ProdRam.friArities ≤ x ∧ x < Hop3ProdRam.friArities + Hop3ProdRam.maxFriRounds) ∧
            ¬ (Hop3ProdRam.friCum ≤ x ∧ x < Hop3ProdRam.friCum + Hop3ProdRam.maxFriRounds + 1)) s.mem s18.mem := by
          intro x ⟨h0, h1, h2, h6, h10, h11, h12, h13, hAr, hCu⟩
          rw [fr18 x ⟨h0, h1, h2, h11⟩, m14, hr13Nat, memWrite_ne (by omega),
            m13, memWrite_ne h6, m12, memWrite_ne h13, m11, memWrite_ne h10,
            m10, hrNat, memWrite_ne (by omega), fr9 x ⟨h0, h1, h2, h12, h13⟩]
        have hfri18 : Hop3FriRamInv s18.mem fri :=
          frame_congr_fri (memAgreeOn_mono (fun x hx => by
            unfold frame at hx
            refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_, ?_, ?_, ?_, ?_, hx.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2⟩ <;>
              (have := hx.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)) hFr18) hfri
        have hDropStep : (if (dh.drop pendIdx).head? = some (curH - a) then (dh.drop pendIdx).tail else dh.drop pendIdx) =
            dh.drop pendIdx' := by
          by_cases hpLt : pendIdx < dh.length
          · have hHead : (dh.drop pendIdx).head? = some dh[pendIdx] := by
              rw [hDropHead, List.getElem?_eq_getElem hpLt]
            rw [hHead, hDropTail]
            by_cases heq : dh[pendIdx] = curH - a
            · simp [pendIdx', hpLt, heq]
            · simp [pendIdx', hpLt, heq]
          · have hHead : (dh.drop pendIdx).head? = none := by
              rw [hDropHead, List.getElem?_eq_none (by omega)]
            simp [pendIdx', hpLt, hHead]
        have hPwDrop : (dh.drop pendIdx).Pairwise (· > ·) :=
          (distinctLogHeights_pairwise fri.logBlowup shape).drop
        have hBelow' : ∀ x ∈ dh.drop pendIdx', x < curH - a := by
          rw [← hDropStep]
          cases hdp : dh.drop pendIdx with
          | nil => simp
          | cons next rest =>
            have hnext : a ≤ curH - next := by
              have := logArityForRound_le_toNext curH next fri.logFinalHeight fri.maxLogArity
              simpa only [a, hdp, List.head?_cons] using this
            have hlt : next < curH := hbelow next (by rw [hdp]; exact List.mem_cons_self)
            rw [hdp, List.pairwise_cons] at hPwDrop
            simp only [List.head?_cons, List.tail_cons, Option.some.injEq]
            split
            · intro x hx; have := hPwDrop.1 x hx; omega
            · next hne =>
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · have := hPwDrop.1 x hx; omega
        have hPref' : (pref ++ [a]) ++
            foldScheduleFrom fri.logFinalHeight fri.maxLogArity ((curH - a) - fri.logFinalHeight) (curH - a) (dh.drop pendIdx') =
            arFull := by
          have hUnf : foldScheduleFrom fri.logFinalHeight fri.maxLogArity (curH - fri.logFinalHeight) curH (dh.drop pendIdx) =
              a :: foldScheduleFrom fri.logFinalHeight fri.maxLogArity ((curH - a) - fri.logFinalHeight) (curH - a) (dh.drop pendIdx') := by
            have hposD : ∃ k, curH - fri.logFinalHeight = k + 1 := ⟨curH - fri.logFinalHeight - 1, by omega⟩
            obtain ⟨k, hk⟩ := hposD
            conv_lhs => rw [hk, foldScheduleFrom]
            rw [ite_eq_right (by omega)]
            dsimp only
            congr 1
            rw [hDropStep]
            exact foldScheduleFrom_fuel_irrel hmlaPos (by omega) (Nat.le_refl _)
              (distinctLogHeights_pairwise fri.logBlowup shape).drop hBelow'
          rw [← hpref, hUnf, List.append_assoc, List.singleton_append]
        have hpendLe' : pendIdx' ≤ dh.length := by
          dsimp only [pendIdx']; split
          · split <;> omega
          · exact hpendLe
        have har18 : ∀ (i : Nat) (hi : i < (pref ++ [a]).length),
            s18.mem (Hop3ProdRam.friArities + i) = cell (pref ++ [a])[i] := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hilt : i < pref.length
          · rw [List.getElem_append_left hilt,
              fr18 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
              m14, hr13Nat, memWrite_ne (by unfold Hop3ProdRam.friArities Hop3ProdRam.friCum Hop3ProdRam.maxFriRounds at *; omega),
              m13, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
              m12, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
              m11, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
              m10, hrNat, memWrite_ne (by omega),
              fr9 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
              har i hilt]
          · have hieq : i = pref.length := by omega
            subst hieq
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            rw [fr18 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
              m14, hr13Nat, memWrite_ne (by unfold Hop3ProdRam.friArities Hop3ProdRam.friCum Hop3ProdRam.maxFriRounds at *; omega),
              m13, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
              m12, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
              m11, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
              m10, hrNat, Nat.add_comm pref.length Hop3ProdRam.friArities, memWrite_same, ht12_9]; rfl
        have hcum18 : ∀ i ≤ (pref ++ [a]).length,
            s18.mem (Hop3ProdRam.friCum + i) = cell (cumLogArity (pref ++ [a]) i) := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hle : i ≤ pref.length
          · rw [hCumPrefix pref a i hle,
              fr18 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
              m14, hr13Nat, memWrite_ne (by omega),
              m13, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
              m12, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
              m11, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
              m10, hrNat, memWrite_ne (by unfold Hop3ProdRam.friArities Hop3ProdRam.friCum Hop3ProdRam.maxFriRounds at *; omega),
              fr9 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
              hcum i hle]
          · have hieq : i = pref.length + 1 := by omega
            subst hieq
            rw [hCumNext pref a,
              fr18 _ (by unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
              m14, hr13Nat, Nat.add_comm (pref.length + 1) Hop3ProdRam.friCum, memWrite_same,
              m13, memWrite_ne (by decide), m12, memWrite_same, Nat.add_comm]; rfl
        obtain ⟨f19, s19, hf19, hs19, p19, ⟨cap19, r19, ar19, cu19, fr19⟩, run19⟩ :=
          ih (curH - a) pendIdx' (pref ++ [a]) (by omega) (by omega) hdh33 hpendLe'
            (by rw [List.length_append, List.length_singleton]; omega) hBelow' hPref' f18 s18 p18
            ⟨hfri18,
             by rw [fr18 _ (by decide), m14, hr13Nat,
               memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
               m13, memWrite_same, List.length_append, List.length_singleton],
             (hFr18 _ (by decide)).trans ht9,
             by rw [fr18 _ (by decide), m14, hr13Nat,
               memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
               m13, memWrite_ne (by decide), m12, memWrite_ne (by decide), m11, memWrite_same],
             ht11_18,
             fun i hi => (hFr18 _ (by
               unfold Ram.ARG0 Ram.ARG1 Ram.RET0 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH Hop3ProdRam.friArities Hop3ProdRam.friCum Hop3ProdRam.maxFriRounds
               omega)).trans (hdist i hi),
             har18, hcum18⟩ run18
        exact ⟨f19, s19, by omega, by omega, p19, ⟨cap19, r19, ar19, cu19, memAgreeOn_trans hFr18 fr19⟩, run19⟩
  intro fuel s hp ⟨hfri, hne, hfinAll, hdh32, ht5, ht6, ht9, ht10, ht11, hcum0, hdist⟩ run
  cases hdhEq : dh with
  | nil => exact absurd hdhEq (distinctLogHeights_ne_nil hne)
  | cons tallest rest =>
    have htall : tallest = logMaxHeight fri.logBlowup shape := distinctLogHeights_head_eq hdhEq
    have hpw : dh.Pairwise (· > ·) := distinctLogHeights_pairwise fri.logBlowup shape
    rw [hdhEq, List.pairwise_cons] at hpw
    have hdhLen33 : dh.length ≤ 33 := by
      have hgen : ∀ (B : Nat) (l : List Nat), l.Pairwise (· > ·) → (∀ x ∈ l, x < B) → l.length ≤ B := by
        intro B
        induction B with
        | zero =>
          intro l _ hlt
          cases l with
          | nil => exact Nat.le_refl 0
          | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
        | succ B ih =>
          intro l hpl hlt
          cases l with
          | nil => exact Nat.zero_le _
          | cons x xs =>
            rw [List.pairwise_cons] at hpl
            have := ih xs hpl.2 fun y hy => by have := hpl.1 y hy; have := hlt x List.mem_cons_self; omega
            simp; omega
      exact hgen 33 dh (distinctLogHeights_pairwise fri.logBlowup shape) fun x hx => by
        have := hdh32 x hx; omega
    have hDrop1 : dh.drop 1 = rest := by simp [hdhEq]
    have hPref0 : [] ++ foldScheduleFrom fri.logFinalHeight fri.maxLogArity
        (logMaxHeight fri.logBlowup shape - fri.logFinalHeight)
        (logMaxHeight fri.logBlowup shape) (dh.drop 1) = arFull := by
      rw [List.nil_append, hDrop1]
      simp only [arFull, scheduleOfShape, show distinctLogHeights fri.logBlowup shape = dh from rfl,
        hdhEq, foldSchedule, htall]
    exact hLoop (logMaxHeight fri.logBlowup shape - fri.logFinalHeight)
      (logMaxHeight fri.logBlowup shape) 1 [] (Nat.le_refl _)
      (by have := hdh32 tallest (by rw [hdhEq]; exact List.mem_cons_self); omega)
      hdhLen33 (by rw [hdhEq]; simp) (Nat.zero_le _)
      (by rw [hDrop1, ← htall]; exact hpw.1) hPref0 fuel s hp
      ⟨hfri, ht6, ht9, ht10, ht11, hdist, (fun _ hi => by cases hi),
       fun i hi => by
         have hi0 : i = 0 := by simpa using hi
         subst hi0; simpa using hcum0⟩ run

private theorem exec_horLoop {fri : FriParams} {shape : ClaimShape}
    (cHor : CodeAt prog 13385 horLoopCode) :
    ExecLeadsP prog pubIo memSize tape 13385 13500
      (fun s =>
        let ar := scheduleOfShape fri shape
        let logMaxH := logMaxHeight fri.logBlowup shape
        Hop3FriRamInv s.mem fri ∧
        FriShapeRamInv s.mem fri shape ∧
        shape.flatten ≠ [] ∧
        (∀ m ∈ shape.flatten, fri.logFinalHeight ≤ m.logDegree + fri.logBlowup) ∧
        ar.length ≤ Hop3ProdRam.maxFriRounds ∧
        s.mem (t 5) = cell logMaxH ∧
        s.mem (t 6) = cell ar.length ∧
        s.mem (t 9) = cell 0 ∧
        (∀ i ≤ ar.length, s.mem (Hop3ProdRam.friCum + i) = cell (cumLogArity ar i)))
      (fun s u =>
        let ar := scheduleOfShape fri shape
        let logMaxH := logMaxHeight fri.logBlowup shape
        (∀ r ≤ ar.length, u.mem (Hop3ProdRam.hToR + (logMaxH - cumLogArity ar r)) = cell r) ∧
        (∀ (m : Nat) (hm : m < shape.flatten.length),
          u.mem (Hop3ProdRam.matOidxStart + m) =
            cell (matOidxPrefix fri.logBlowup shape.flatten (shape.flatten[m].logDegree + fri.logBlowup) m)) ∧
        MemAgreeOn (fun a => a ≠ t 9 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧ a ≠ t 12 ∧
          ¬ (Hop3ProdRam.hToR ≤ a ∧ a < Hop3ProdRam.hToR + 33) ∧
          ¬ (Hop3ProdRam.matOidxStart ≤ a ∧ a < Hop3ProdRam.matOidxStart + Hop3ProdRam.maxMats)) s.mem u.mem) := by
  have hsp : horLoopCode =
      emitLoadAbs (t 6) ++
      ([insAddi 1, insMovFromR0 2] ++
       (emitLoadAbs (t 9) ++
        ([insBeq 2 13500] ++
         (emitLoadIdxSub Hop3ProdRam.friCum (t 9) (t 5) (t 10) ++
          (emitStoreR0IdxFrom Hop3ProdRam.hToR (t 10) (t 9) ++
           (emitSetCell 0 (t 11) ++
            (emitStoreR0Abs (t 12) ++
             (emitLoopCmp (t 3) (t 12) 13490 ++
              (emitLoadIdx Hop3ProdRam.matLh (t 12) ++
               ([insMovFromR0 2] ++
                (emitLoadAbs (t 10) ++
                 ([insBne 2 13480] ++
                  (emitStoreR0IdxFrom Hop3ProdRam.matOidxStart (t 12) (t 11) ++
                   (emitLoadIdxAdd Hop3ProdRam.matNpts (t 12) (t 11) (t 11) ++
                    (emitIncCell (t 12) ++
                     ([insJmp 13433] ++
                      (emitIncCell (t 9) ++ [insJmp 13385]))))))))))))))))) := by
    simp [horLoopCode, List.append_assoc]
  rw [hsp] at cHor
  obtain ⟨cLd6, r1⟩ := codeAt_split cHor (n := 3) rfl
  obtain ⟨cAddMv, r2⟩ := codeAt_split r1 (n := 2) rfl
  obtain ⟨cLd9, r3⟩ := codeAt_split r2 (n := 3) rfl
  obtain ⟨cBeqExit, r4⟩ := codeAt_split r3 (n := 1) rfl
  obtain ⟨cSubH, r5⟩ := codeAt_split r4 (n := 16) rfl
  obtain ⟨cStH2R, r6⟩ := codeAt_split r5 (n := 12) rfl
  obtain ⟨cSet11, r7⟩ := codeAt_split r6 (n := 6) rfl
  obtain ⟨cSet12, r8⟩ := codeAt_split r7 (n := 5) rfl
  obtain ⟨cCmpM, r9⟩ := codeAt_split r8 (n := 8) rfl
  obtain ⟨cLdLh, r10⟩ := codeAt_split r9 (n := 6) rfl
  obtain ⟨cMvLh, r11⟩ := codeAt_split r10 (n := 1) rfl
  obtain ⟨cLdHr, r12⟩ := codeAt_split r11 (n := 3) rfl
  obtain ⟨cBneM, r13⟩ := codeAt_split r12 (n := 1) rfl
  obtain ⟨cStOi, r14⟩ := codeAt_split r13 (n := 12) rfl
  obtain ⟨cAddNp, r15⟩ := codeAt_split r14 (n := 16) rfl
  obtain ⟨cIncM, r16⟩ := codeAt_split r15 (n := 9) rfl
  obtain ⟨cJmpM, r17⟩ := codeAt_split r16 (n := 1) rfl
  obtain ⟨cIncR, cJmpR⟩ := codeAt_split r17 (n := 9) rfl
  set ar := scheduleOfShape fri shape
  set logMaxH := logMaxHeight fri.logBlowup shape
  set mats := shape.flatten
  -- Inner loop `13433..13490` (`p4_oidx_loop`) for a fixed target height `hR ≤ 32`:
  have hInner : ∀ (hR : Nat) (hhR32 : hR ≤ 32) (remM : Nat) (hremM : remM ≤ mats.length),
      ExecLeadsP prog pubIo memSize tape 13433 13490
        (fun s =>
          FriShapeRamInv s.mem fri shape ∧
          s.mem (t 10) = cell hR ∧
          s.mem (t 11) = cell (matOidxPrefix fri.logBlowup mats hR (mats.length - remM)) ∧
          s.mem (t 12) = cell (mats.length - remM))
        (fun s u =>
          (∀ (m : Nat) (hm : m < mats.length), mats.length - remM ≤ m →
            mats[m].logDegree + fri.logBlowup = hR →
            u.mem (Hop3ProdRam.matOidxStart + m) = cell (matOidxPrefix fri.logBlowup mats hR m)) ∧
          MemAgreeOn (fun a => a ≠ t 11 ∧ a ≠ t 12 ∧
            ∀ (m : Nat) (hm : m < mats.length), mats.length - remM ≤ m →
              mats[m].logDegree + fri.logBlowup = hR → a ≠ Hop3ProdRam.matOidxStart + m) s.mem u.mem) := by
    intro hR hhR32 remM
    induction remM with
    | zero =>
      intro _ fuel s hp ⟨hs, _, _, ht12⟩ run
      have hcap : mats.length ≤ Hop3ProdRam.maxMats := hs.matsCap
      obtain ⟨f1, s1, hf1, hs1, p1, m1, run1⟩ :=
        exec_loopCmp (lim := mats.length) (idx := mats.length) (by decide) (by decide) (by decide)
          (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega)
          (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega) cCmpM
          fuel s hp ⟨hs.memTotalMats, by simpa using ht12⟩ run
      rw [ite_eq_left rfl] at p1
      exact ⟨f1, s1, by omega, by omega, p1, ⟨fun m hm hge _ => by omega, fun _ _ => by rw [m1]⟩, run1⟩
    | succ remM ih =>
      intro hremM fuel s hp ⟨hs, ht10, ht11, ht12⟩ run
      set m := mats.length - (remM + 1)
      have hmLt : m < mats.length := by omega
      have hcap : mats.length ≤ Hop3ProdRam.maxMats := hs.matsCap
      have hms := hs.matsOk m hmLt
      set lh := mats[m].logDegree + fri.logBlowup
      have hLh32 : lh ≤ 32 := hms.1
      obtain ⟨f1, s1, hf1, hs1, p1, m1, run1⟩ :=
        exec_loopCmp (lim := mats.length) (idx := m) (by decide) (by decide) (by decide)
          (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega)
          (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega) cCmpM
          fuel s hp ⟨hs.memTotalMats, ht12⟩ run
      rw [ite_eq_right (by omega)] at p1
      have hmNat : (s1.mem (t 12)).c0.toNat = m := by
        rw [m1, ht12]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega)
      obtain ⟨f2, s2, hf2, hs2, p2, ⟨_, _, v2, m2, _, _⟩, run2⟩ :=
        exec_emitLoadIdx (by decide) cLdLh f1 s1 p1
          (by dsimp only; rw [hmNat]; rw [gl_order_val]; unfold Hop3ProdRam.matLh Hop3ProdRam.maxMats at *; omega) run1
      obtain ⟨f3, s3, hf3, hs3, p3, e3, run3⟩ := exec_movFromR0 2 (by decide) (codeAt_head cMvLh) f2 s2 p2 trivial run2
      obtain ⟨f4, s4, hf4, hs4, p4, e4, run4⟩ := exec_emitLoadAbs (by decide) cLdHr f3 s3 p3 trivial run3
      have hs4_eq : s4.r0 = Goldilocks.ofNat hR ∧ s4.getReg 2 = Goldilocks.ofNat lh ∧ s4.mem = s.mem := by
        rw [e4, e3]; simp only [VmState.setReg, VmState.getReg, m2, v2, hmNat]
        rw [m1, ht10, Nat.add_comm m Hop3ProdRam.matLh, hms.2.2.2.2.1]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨f5, s5, hf5, hs5, run5, br5⟩ := exec_bne_split (rs := 2) (by decide) (by decide) (codeAt_head cBneM) p4 run4
      have hStep : ∃ f8 s8, f8 < f5 ∧ s5.step < s8.step ∧ s8.pc = 13433 ∧
          s8.mem (t 11) = cell (matOidxPrefix fri.logBlowup mats hR (m + 1)) ∧
          s8.mem (t 12) = cell (m + 1) ∧
          (lh = hR → s8.mem (Hop3ProdRam.matOidxStart + m) = cell (matOidxPrefix fri.logBlowup mats hR m)) ∧
          MemAgreeOn (fun a => a ≠ t 11 ∧ a ≠ t 12 ∧ (lh = hR → a ≠ Hop3ProdRam.matOidxStart + m)) s.mem s8.mem ∧
          runMicroVmFuel prog pubIo memSize tape f8 s8 = some true := by
        have hPrefSucc : matOidxPrefix fri.logBlowup mats hR (m + 1) =
            matOidxPrefix fri.logBlowup mats hR m + (if lh = hR then mats[m].numPoints else 0) := by
          unfold matOidxPrefix
          rw [List.take_succ_eq_append_getElem hmLt, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
        rcases br5 with ⟨hne, e5⟩ | ⟨heq, e5⟩
        · rw [hs4_eq.1, hs4_eq.2.1] at hne
          have hneN : lh ≠ hR := fun h => hne (by rw [h])
          obtain ⟨f6, s6, hf6, hs6, p6, m6, run6⟩ :=
            exec_incCell (by decide) cIncM f5 s5 (by rw [e5]) (by dsimp only; rw [e5, hs4_eq.2.2, ht12]) run5
          obtain ⟨f7, s7, hf7, hs7, p7, e7, run7⟩ := exec_jmp (by decide) (codeAt_head cJmpM) f6 s6 p6 trivial run6
          refine ⟨f7, s7, by omega, by omega, p7, ?_, by rw [e7, m6, memWrite_same],
            fun h => absurd h hneN, fun a ha => by rw [e7, m6, memWrite_ne ha.2.1, e5, hs4_eq.2.2], run7⟩
          rw [hPrefSucc, ite_eq_right hneN, Nat.add_zero, e7, m6, memWrite_ne (by decide), e5, hs4_eq.2.2, ht11]
        · rw [hs4_eq.1, hs4_eq.2.1] at heq
          have heqN : lh = hR := (gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega)
            (by rw [gl_order_val]; omega) heq).symm
          have hm5 : (s5.mem (t 12)).c0.toNat = m := by
            rw [e5, hs4_eq.2.2, ht12]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Hop3ProdRam.maxMats at *; omega)
          obtain ⟨f6, s6, hf6, hs6, p6, ⟨_, m6, _⟩, run6⟩ :=
            exec_emitStoreR0IdxFrom (by decide) (by decide) cStOi f5 s5 (by rw [e5])
              (by dsimp only; rw [hm5]; rw [gl_order_val]; unfold Hop3ProdRam.matOidxStart Hop3ProdRam.maxMats at *; omega) run5
          obtain ⟨f7, s7, hf7, hs7, p7, m7, run7⟩ :=
            exec_loadIdxAdd (idx := m) (v := mats[m].numPoints) (addVal := matOidxPrefix fri.logBlowup mats hR m)
              (by decide) (by decide) (by decide)
              (by rw [gl_order_val]; unfold Hop3ProdRam.matNpts Hop3ProdRam.maxMats at *; omega) cAddNp f6 s6 p6
              ⟨by rw [m6, hm5, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega), e5, hs4_eq.2.2, ht12],
               by rw [m6, hm5, memWrite_ne (by unfold Hop3ProdRam.matNpts Hop3ProdRam.matOidxStart Hop3ProdRam.maxMats at *; omega),
                 e5, hs4_eq.2.2, Nat.add_comm m Hop3ProdRam.matNpts, hms.2.2.2.2.2.2],
               by rw [m6, hm5, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega), e5, hs4_eq.2.2, ht11]⟩ run6
          obtain ⟨f8, s8, hf8, hs8, p8, m8, run8⟩ :=
            exec_incCell (by decide) cIncM f7 s7 p7
              (by dsimp only; rw [m7, memWrite_ne (by decide), m6, hm5,
                memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega), e5, hs4_eq.2.2, ht12]) run7
          obtain ⟨f9, s9, hf9, hs9, p9, e9, run9⟩ := exec_jmp (by decide) (codeAt_head cJmpM) f8 s8 p8 trivial run8
          refine ⟨f9, s9, by omega, by omega, p9, ?_, by rw [e9, m8, memWrite_same], fun _ => ?_, fun a ha => ?_, run9⟩
          · rw [hPrefSucc, ite_eq_left heqN, e9, m8, memWrite_ne (by decide), m7, memWrite_same]
          · rw [e9, m8, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega),
              m7, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega),
              m6, hm5, Nat.add_comm m Hop3ProdRam.matOidxStart, memWrite_same, e5, hs4_eq.2.2, ht11]; rfl
          · rw [e9, m8, memWrite_ne ha.2.1, m7, memWrite_ne ha.1, m6, hm5,
              Nat.add_comm m Hop3ProdRam.matOidxStart, memWrite_ne (ha.2.2 heqN), e5, hs4_eq.2.2]
      obtain ⟨f8, s8, hf8, hs8, p8, ht11_8, ht12_8, hOi8, fr8, run8⟩ := hStep
      have hs8 : FriShapeRamInv s8.mem fri shape :=
        frame_congr_shape (memAgreeOn_mono (fun a ha => by
          unfold frame at ha
          refine ⟨?_, ?_, fun _ => ?_⟩
          · have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega
          · have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega
          · have := ha.2.2.2.2.2.2.2.1; omega) fr8) hs
      have hmSucc : m + 1 = mats.length - remM := by omega
      obtain ⟨f9, s9, hf9, hs9, p9, ⟨hAll9, fr9⟩, run9⟩ :=
        ih (by omega) f8 s8 p8
          ⟨hs8, (fr8 _ ⟨by decide, by decide, fun _ => by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega⟩).trans ht10,
           by rw [← hmSucc]; exact ht11_8, by rw [← hmSucc]; exact ht12_8⟩ run8
      refine ⟨f9, s9, by omega, by omega, p9, ⟨fun j hj hge hjh => ?_, fun a ha => ?_⟩, run9⟩
      · by_cases hjm : j = m
        · subst hjm
          have hFrJ : s9.mem (Hop3ProdRam.matOidxStart + m) = s8.mem (Hop3ProdRam.matOidxStart + m) :=
            fr9 _ ⟨by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega,
              by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega,
              fun m' _ hge' _ => by omega⟩
          rw [hFrJ, hOi8 hjh]
        · exact hAll9 j hj (by omega) hjh
      · exact (fr9 a ⟨ha.1, ha.2.1, fun m' hm' hge' => ha.2.2 m' hm' (by omega)⟩).trans
          (fr8 a ⟨ha.1, ha.2.1, fun heq => ha.2.2 m hmLt (by omega) heq⟩)
  -- Outer loop `13385..13500` (`p4_hor_loop`), iterating `r` from `0` to `ar.length`:
  have hOuter : ∀ (remR : Nat) (hremR : remR ≤ ar.length + 1),
      ExecLeadsP prog pubIo memSize tape 13385 13500
        (fun s =>
          Hop3FriRamInv s.mem fri ∧
          FriShapeRamInv s.mem fri shape ∧
          shape.flatten ≠ [] ∧
          (∀ m ∈ shape.flatten, fri.logFinalHeight ≤ m.logDegree + fri.logBlowup) ∧
          ar.length ≤ Hop3ProdRam.maxFriRounds ∧
          s.mem (t 5) = cell logMaxH ∧
          s.mem (t 6) = cell ar.length ∧
          s.mem (t 9) = cell (ar.length + 1 - remR) ∧
          (∀ i ≤ ar.length, s.mem (Hop3ProdRam.friCum + i) = cell (cumLogArity ar i)) ∧
          (∀ r < ar.length + 1 - remR, s.mem (Hop3ProdRam.hToR + (logMaxH - cumLogArity ar r)) = cell r) ∧
          (∀ (m : Nat) (hm : m < mats.length) (r : Nat), r < ar.length + 1 - remR →
            mats[m].logDegree + fri.logBlowup = logMaxH - cumLogArity ar r →
            s.mem (Hop3ProdRam.matOidxStart + m) = cell (matOidxPrefix fri.logBlowup mats (mats[m].logDegree + fri.logBlowup) m)))
        (fun s u =>
          (∀ r ≤ ar.length, u.mem (Hop3ProdRam.hToR + (logMaxH - cumLogArity ar r)) = cell r) ∧
          (∀ (m : Nat) (hm : m < mats.length),
            u.mem (Hop3ProdRam.matOidxStart + m) =
              cell (matOidxPrefix fri.logBlowup mats (mats[m].logDegree + fri.logBlowup) m)) ∧
          MemAgreeOn (fun a => a ≠ t 9 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧ a ≠ t 12 ∧
            ¬ (Hop3ProdRam.hToR ≤ a ∧ a < Hop3ProdRam.hToR + 33) ∧
            ¬ (Hop3ProdRam.matOidxStart ≤ a ∧ a < Hop3ProdRam.matOidxStart + Hop3ProdRam.maxMats)) s.mem u.mem) := by
    intro remR
    induction remR with
    | zero =>
      intro _ fuel s hp ⟨hfri, _, hne, hfinAll, harCap, _, ht6, ht9, _, hH2R, hMatOi⟩ run
      have hmlaPos : 0 < fri.maxLogArity := by have := hfri.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      obtain ⟨f1, s1, hf1, hs1, p1, e1, run1⟩ := exec_emitLoadAbs (by decide) cLd6 fuel s hp trivial run
      obtain ⟨f2, s2, hf2, hs2, p2, e2, run2⟩ := exec_addi 1 (codeAt_head cAddMv) f1 s1 p1 trivial run1
      obtain ⟨f3, s3, hf3, hs3, p3, e3, run3⟩ := exec_movFromR0 2 (by decide) (cAddMv 1 (by decide)) f2 s2 p2 trivial run2
      obtain ⟨f4, s4, hf4, hs4, p4, e4, run4⟩ := exec_emitLoadAbs (by decide) cLd9 f3 s3 p3 trivial run3
      have hs4_eq : s4.r0 = Goldilocks.ofNat (ar.length + 1) ∧
          s4.getReg 2 = Goldilocks.ofNat (ar.length + 1) ∧ s4.mem = s.mem := by
        rw [e4, e3, e2, e1]; simp only [VmState.setReg, VmState.getReg, ht6, ht9, Nat.sub_zero,
          cell, GoldilocksExt5.embed, gl_add_ofNat_eq]
        exact ⟨trivial, trivial, trivial⟩
      obtain ⟨f5, s5, hf5, hs5, run5, br5⟩ := exec_beq_split (rs := 2) (by decide) (by decide) (codeAt_head cBeqExit) p4 run4
      rcases br5 with ⟨_, e5⟩ | ⟨hne5, _⟩
      · refine ⟨f5, s5, by omega, by omega, by rw [e5], ⟨fun r hr => ?_, fun m hm => ?_, fun _ _ => by rw [e5, hs4_eq.2.2]⟩, run5⟩
        · rw [e5, hs4_eq.2.2]; exact hH2R r (by omega)
        · obtain ⟨r, hr, hhit⟩ := scheduleOfShape_hits hmlaPos hfinAll mats[m] (List.getElem_mem hm)
          have hr' : r ≤ ar.length := hr
          have hhit' : mats[m].logDegree + fri.logBlowup = logMaxH - cumLogArity ar r := by
            change mats[m].logDegree + fri.logBlowup + cumLogArity ar r = logMaxH at hhit; omega
          rw [e5, hs4_eq.2.2]
          exact hMatOi m hm r (by omega) hhit'
      · rw [hs4_eq.1, hs4_eq.2.1] at hne5; exact absurd rfl hne5
    | succ remR ih =>
      intro hremR fuel s hp ⟨hfri, hs, hne, hfinAll, harCap, ht5, ht6, ht9, hcum, hH2R, hMatOi⟩ run
      set r := ar.length + 1 - (remR + 1)
      have hrLe : r ≤ ar.length := by omega
      have hmlaPos : 0 < fri.maxLogArity := by have := hfri.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      have hArPos : ∀ a ∈ ar, 0 < a := by
        cases hdh : distinctLogHeights fri.logBlowup shape with
        | nil => exact absurd hdh (distinctLogHeights_ne_nil hne)
        | cons hd tl =>
          have hpw := distinctLogHeights_pairwise fri.logBlowup shape
          rw [hdh] at hpw
          intro a ha
          have hb := foldSchedule_bounds hpw hmlaPos a (by simpa [ar, scheduleOfShape, hdh] using ha)
          omega
      have hArSum : ar.sum = logMaxH - fri.logFinalHeight := by
        cases hdh : distinctLogHeights fri.logBlowup shape with
        | nil => exact absurd hdh (distinctLogHeights_ne_nil hne)
        | cons hd tl =>
          have htall := distinctLogHeights_head_eq hdh
          have hpw := distinctLogHeights_pairwise fri.logBlowup shape
          rw [hdh] at hpw
          simpa [ar, scheduleOfShape, hdh, htall, logMaxH] using foldSchedule_sum hpw hmlaPos
      have hLogMax32 : logMaxH ≤ 32 := by
        cases hdh : distinctLogHeights fri.logBlowup shape with
        | nil => exact absurd hdh (distinctLogHeights_ne_nil hne)
        | cons hd tl =>
          have htall := distinctLogHeights_head_eq hdh
          have hmem : hd ∈ distinctLogHeights fri.logBlowup shape := by rw [hdh]; exact List.mem_cons_self
          obtain ⟨m0, hm0, hdeg0⟩ := mem_distinctLogHeights.mp hmem
          obtain ⟨idx0, hidx0, rfl⟩ := List.mem_iff_getElem.mp hm0
          have := (hs.matsOk idx0 hidx0).1
          omega
      have hCumLe : cumLogArity ar r ≤ logMaxH := by
        have := cumLogArity_le_sum ar r; omega
      set hR := logMaxH - cumLogArity ar r
      have hhR32 : hR ≤ 32 := by omega
      obtain ⟨f1, s1, hf1, hs1, p1, e1, run1⟩ := exec_emitLoadAbs (by decide) cLd6 fuel s hp trivial run
      obtain ⟨f2, s2, hf2, hs2, p2, e2, run2⟩ := exec_addi 1 (codeAt_head cAddMv) f1 s1 p1 trivial run1
      obtain ⟨f3, s3, hf3, hs3, p3, e3, run3⟩ := exec_movFromR0 2 (by decide) (cAddMv 1 (by decide)) f2 s2 p2 trivial run2
      obtain ⟨f4, s4, hf4, hs4, p4, e4, run4⟩ := exec_emitLoadAbs (by decide) cLd9 f3 s3 p3 trivial run3
      have hs4_eq : s4.r0 = Goldilocks.ofNat r ∧ s4.getReg 2 = Goldilocks.ofNat (ar.length + 1) ∧ s4.mem = s.mem := by
        rw [e4, e3, e2, e1]; simp only [VmState.setReg, VmState.getReg, ht6, ht9,
          cell, GoldilocksExt5.embed, gl_add_ofNat_eq]
        exact ⟨trivial, trivial, trivial⟩
      obtain ⟨f5, s5, hf5, hs5, run5, br5⟩ := exec_beq_split (rs := 2) (by decide) (by decide) (codeAt_head cBeqExit) p4 run4
      rcases br5 with ⟨heq5, _⟩ | ⟨_, e5⟩
      · rw [hs4_eq.1, hs4_eq.2.1] at heq5
        exact absurd (gl_ofNat_inj_of_lt
          (by rw [gl_order_val]; unfold Hop3ProdRam.maxFriRounds at *; omega)
          (by rw [gl_order_val]; unfold Hop3ProdRam.maxFriRounds at *; omega) heq5) (by omega)
      obtain ⟨f6, s6, hf6, hs6, p6, m6, run6⟩ :=
        exec_loadIdxSub (idx := r) (v := cumLogArity ar r) (aVal := logMaxH)
          (by decide) (by decide) (by decide)
          (by rw [gl_order_val]; unfold Hop3ProdRam.friCum Hop3ProdRam.maxFriRounds at *; omega)
          hCumLe (by rw [gl_order_val]; omega) cSubH f5 s5 (by rw [e5])
          ⟨by rw [e5, hs4_eq.2.2, ht9],
           by rw [e5, hs4_eq.2.2, Nat.add_comm r Hop3ProdRam.friCum, hcum r hrLe],
           by rw [e5, hs4_eq.2.2, ht5]⟩ run5
      have hhRNat : (s6.mem (t 10)).c0.toNat = hR := by
        rw [m6, memWrite_same]; exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
      obtain ⟨f7, s7, hf7, hs7, p7, ⟨_, m7, _⟩, run7⟩ :=
        exec_emitStoreR0IdxFrom (by decide) (by decide) cStH2R f6 s6 p6
          (by dsimp only; rw [hhRNat]; rw [gl_order_val]; unfold Hop3ProdRam.hToR; omega) run6
      obtain ⟨f8, s8, hf8, hs8, p8, ⟨m8, r0_8⟩, run8⟩ := exec_setCell (by decide) cSet11 f7 s7 p7 trivial run7
      obtain ⟨f9, s9, hf9, hs9, p9, e9, run9⟩ := exec_emitStoreR0Abs (by decide) cSet12 f8 s8 p8 trivial run8
      have hm9 : s9.mem = memWrite (memWrite (memWrite (memWrite s.mem (t 10) (cell hR))
          (Hop3ProdRam.hToR + hR) (cell r)) (t 11) (cell 0)) (t 12) (cell 0) := by
        rw [e9, m8, m7, hhRNat, Nat.add_comm hR Hop3ProdRam.hToR, m6,
          memWrite_ne (by decide), e5, hs4_eq.2.2, ht9, r0_8]; rfl
      have hFr9 (a : Nat) (h10 : a ≠ t 10) (h11 : a ≠ t 11) (h12 : a ≠ t 12) (hH : a ≠ Hop3ProdRam.hToR + hR) :
          s9.mem a = s.mem a := by
        rw [hm9, memWrite_ne h12, memWrite_ne h11, memWrite_ne hH, memWrite_ne h10]
      have hs9 : FriShapeRamInv s9.mem fri shape :=
        frame_congr_shape (fun a ha => hFr9 a
          (by have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)
          (by have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)
          (by have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)
          (by have := ha.2.2.2.2.2.1; omega)) hs
      obtain ⟨f10, s10, hf10, hs10, p10, ⟨hInnerOk, fr10⟩, run10⟩ :=
        hInner hR hhR32 mats.length (Nat.le_refl _) f9 s9 p9
          ⟨hs9,
           by rw [hm9, memWrite_ne (by decide), memWrite_ne (by decide),
             memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega), memWrite_same],
           by rw [hm9, memWrite_ne (by decide), memWrite_same]; simp [matOidxPrefix],
           by rw [hm9, memWrite_same]; simp⟩ run9
      have ht9_10 : s10.mem (t 9) = cell r := by
        rw [fr10 _ ⟨by decide, by decide, fun _ _ _ _ => by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega⟩,
          hFr9 _ (by decide) (by decide) (by decide) (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega), ht9]
      obtain ⟨f11, s11, hf11, hs11, p11, m11, run11⟩ := exec_incCell (by decide) cIncR f10 s10 p10 ht9_10 run10
      obtain ⟨f12, s12, hf12, hs12, p12, e12, run12⟩ := exec_jmp (by decide) (codeAt_head cJmpR) f11 s11 p11 trivial run11
      have hFr12 : MemAgreeOn (fun a => a ≠ t 9 ∧ a ≠ t 10 ∧ a ≠ t 11 ∧ a ≠ t 12 ∧
          ¬ (Hop3ProdRam.hToR ≤ a ∧ a < Hop3ProdRam.hToR + 33) ∧
          ¬ (Hop3ProdRam.matOidxStart ≤ a ∧ a < Hop3ProdRam.matOidxStart + Hop3ProdRam.maxMats)) s.mem s12.mem := by
        intro a ⟨h9, h10, h11, h12, hH, hM⟩
        rw [e12, m11, memWrite_ne h9,
          fr10 a ⟨h11, h12, fun m' hm' _ _ => by have hcap : mats.length ≤ Hop3ProdRam.maxMats := hs.matsCap; omega⟩,
          hFr9 a h10 h11 h12 (by omega)]
      have hDistinctH : ∀ r' < r, logMaxH - cumLogArity ar r' ≠ hR := fun r' hr' => by
        have hlt := cumLogArity_strictMono hArPos hr' hrLe
        have hle' : cumLogArity ar r' ≤ logMaxH := Nat.le_trans (Nat.le_of_lt hlt) hCumLe
        omega
      have hrSucc : r + 1 = ar.length + 1 - remR := by omega
      have hH2R12 : ∀ r' < ar.length + 1 - remR, s12.mem (Hop3ProdRam.hToR + (logMaxH - cumLogArity ar r')) = cell r' := by
        intro r' hr'
        by_cases hrr' : r' = r
        · subst hrr'
          rw [e12, m11, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega),
            fr10 _ ⟨by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega,
              by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega,
              fun _ _ _ _ => by unfold Hop3ProdRam.hToR Hop3ProdRam.matOidxStart; omega⟩,
            hm9, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega),
            memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega), memWrite_same]
        · have hlt : r' < r := by omega
          have hne := hDistinctH r' hlt
          rw [e12, m11, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega),
            fr10 _ ⟨by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega,
              by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega,
              fun _ _ _ _ => by unfold Hop3ProdRam.hToR Hop3ProdRam.matOidxStart; omega⟩,
            hFr9 _ (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega)
              (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega)
              (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega) (by omega),
            hH2R r' hlt]
      have hMatOi12 : ∀ (m : Nat) (hm : m < mats.length) (r' : Nat), r' < ar.length + 1 - remR →
          mats[m].logDegree + fri.logBlowup = logMaxH - cumLogArity ar r' →
          s12.mem (Hop3ProdRam.matOidxStart + m) =
            cell (matOidxPrefix fri.logBlowup mats (mats[m].logDegree + fri.logBlowup) m) := by
        intro m hm r' hr' heqM
        by_cases hrr' : r' = r
        · subst hrr'
          rw [e12, m11, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega),
            hInnerOk m hm (by omega) heqM, heqM]
        · have hlt : r' < r := by omega
          have hne := hDistinctH r' hlt
          rw [e12, m11, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega),
            fr10 _ ⟨by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega,
              by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega,
              fun m' hm' _ heqM' heqA => by
                have hmeq : m = m' := by omega
                subst hmeq; exact hne (heqM.symm.trans heqM')⟩,
            hFr9 _ (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega)
              (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega)
              (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega)
              (by unfold Hop3ProdRam.hToR Hop3ProdRam.matOidxStart; omega),
            hMatOi m hm r' hlt heqM]
      have hfri12 : Hop3FriRamInv s12.mem fri :=
        frame_congr_fri (memAgreeOn_mono (fun a ha => by
          unfold frame at ha
          refine ⟨?_, ?_, ?_, ?_, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1⟩ <;>
            (have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)) hFr12) hfri
      have hs12 : FriShapeRamInv s12.mem fri shape :=
        frame_congr_shape (memAgreeOn_mono (fun a ha => by
          unfold frame at ha
          refine ⟨?_, ?_, ?_, ?_, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1⟩ <;>
            (have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)) hFr12) hs
      obtain ⟨f13, s13, hf13, hs13, p13, ⟨h13, o13, fr13⟩, run13⟩ :=
        ih (by omega) f12 s12 p12
          ⟨hfri12, hs12, hne, hfinAll, harCap,
           (hFr12 _ (by decide)).trans ht5, (hFr12 _ (by decide)).trans ht6,
           by rw [e12, m11, memWrite_same, hrSucc],
           fun i hi => (hFr12 _ (by
             unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR Hop3ProdRam.matOidxStart Hop3ProdRam.maxMats Hop3ProdRam.friCum
             omega)).trans (hcum i hi),
           hH2R12, hMatOi12⟩ run12
      exact ⟨f13, s13, by omega, by omega, p13, ⟨h13, o13, memAgreeOn_trans hFr12 fr13⟩, run13⟩
  intro fuel s hp ⟨hfri, hs, hne, hfinAll, harCap, ht5, ht6, ht9, hcum⟩ run
  exact hOuter (ar.length + 1) (Nat.le_refl _) fuel s hp
    ⟨hfri, hs, hne, hfinAll, harCap, ht5, ht6, by simpa using ht9, hcum,
     fun _ hr => by omega, fun _ _ _ hr => by omega⟩ run

/-! ## 6. Full Phase 4 FRI Schedule Composition (`12734..13512` & `12728..13512`) -/

/-- **Main Phase 4 FRI Schedule Theorem (`12734..13512`, `778` instrs):**
Certifies `p4_hz_loop` through `p4_hor_done` against `distinctLogHeights`, `maxWidth`,
`maxOpeningsPerHeight`, `scheduleOfShape`, `cumLogArity`, `H_TO_R`, and `MAT_OIDX_START`. -/
theorem exec_friSchedule {fri : FriParams} {shape : ClaimShape}
    (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 12734 13512
      (fun s =>
        Hop3FriRamInv s.mem fri ∧
        FriShapeRamInv s.mem fri shape ∧
        s.mem (t 9) = cell 0)
      (fun s u =>
        Hop3FriRamInv u.mem fri ∧
        FriShapeRamInv u.mem fri shape ∧
        FriScheduleRamInv u.mem fri shape ∧
        MemAgreeOn frame s.mem u.mem) := by
  intro fuel s hp ⟨hfri, hsh, ht9⟩ run
  -- 1. `12734 → 12769` (`p4_hz_loop`)
  obtain ⟨f1, s1, hf1, hs1, p1, ⟨hz1, fr1⟩, run1⟩ :=
    exec_hzLoop rom.cHzLoop fuel s hp ht9 run
  have hF1 : MemAgreeOn frame s.mem s1.mem :=
    memAgreeOn_mono (fun a ha => ⟨by have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega,
      by have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega, ha.2.2.2.1⟩) fr1
  -- 2. `12769 → 12780` (`p4_hz_done`)
  obtain ⟨cHzD1, cHzD2⟩ := codeAt_split rom.cHzDone (n := 6) rfl
  obtain ⟨f2a, s2a, hf2a, hs2a, p2a, ⟨m2a, r0_2a⟩, run2a⟩ := exec_setCell (by decide) cHzD1 f1 s1 p1 trivial run1
  obtain ⟨f2, s2, hf2, hs2, p2, e2, run2⟩ := exec_emitStoreR0Abs (by decide) cHzD2 f2a s2a p2a trivial run2a
  have hm2 : s2.mem = memWrite (memWrite s1.mem (t 7) (cell 0)) (t 9) (cell 0) := by
    rw [e2, m2a, r0_2a]
  have hF2 : MemAgreeOn frame s.mem s2.mem := fun a ha => by
    have := ha.2.2.2.2.2.2.1
    rw [hm2, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega),
      memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega), hF1 a ha]
  -- 3. `12780 → 12891` (`p4_mscan`)
  obtain ⟨f3, s3, hf3, hs3, p3, ⟨mw3, hist3, fr3⟩, run3⟩ :=
    exec_mscan (fri := fri) (shape := shape) rom.cLtBool rom.cMscan f2 s2 p2
      ⟨frame_congr_shape hF2 hsh,
       by rw [hm2, memWrite_ne (by decide), memWrite_same],
       by rw [hm2, memWrite_same],
       fun h hh => by
         rw [hm2, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
           memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega), hz1 h hh]⟩ run2
  have hF3 : MemAgreeOn frame s.mem s3.mem :=
    memAgreeOn_trans hF2 (memAgreeOn_mono (fun a ha => by
      refine ⟨ha.1, ha.2.1, ha.2.2.1, ?_, ?_, ?_, ?_, ha.2.2.2.1⟩ <;>
        (have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)) fr3)
  -- 4. `12891 → 12908` (`p4_mscan_done`)
  have hMsp : mscanDoneCode = emitSetCell 0 (t 8) ++ (emitStoreR0Abs (t 9) ++ emitSetCell 33 (t 10)) := by
    simp [mscanDoneCode, List.append_assoc]
  have cMD := rom.cMscanDone; rw [hMsp] at cMD
  obtain ⟨cMD1, cMD23⟩ := codeAt_split cMD (n := 6) rfl
  obtain ⟨cMD2, cMD3⟩ := codeAt_split cMD23 (n := 5) rfl
  obtain ⟨f4a, s4a, hf4a, hs4a, p4a, ⟨m4a, r0_4a⟩, run4a⟩ := exec_setCell (by decide) cMD1 f3 s3 p3 trivial run3
  obtain ⟨f4b, s4b, hf4b, hs4b, p4b, e4b, run4b⟩ := exec_emitStoreR0Abs (by decide) cMD2 f4a s4a p4a trivial run4a
  obtain ⟨f4, s4, hf4, hs4, p4, ⟨m4, _⟩, run4⟩ := exec_setCell (by decide) cMD3 f4b s4b p4b trivial run4b
  have hm4 : s4.mem = memWrite (memWrite (memWrite s3.mem (t 8) (cell 0)) (t 9) (cell 0)) (t 10) (cell 33) := by
    rw [m4, e4b, m4a, r0_4a]
  have hF4 : MemAgreeOn frame s.mem s4.mem := fun a ha => by
    have := ha.2.2.2.2.2.2.1
    rw [hm4, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega),
      memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega),
      memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega), hF3 a ha]
  -- 5. `12908 → 12990` (`p4_dh_loop`)
  obtain ⟨f5, s5, hf5, hs5, p5, ⟨mo5, dhLen5, dh5, fr5⟩, run5⟩ :=
    exec_dhLoop (fri := fri) (shape := shape) rom.cLtBool rom.cDhLoop f4 s4 p4
      ⟨frame_congr_shape hF4 hsh,
       by rw [hm4, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
       by rw [hm4, memWrite_ne (by decide), memWrite_same],
       by rw [hm4, memWrite_same],
       fun h hh => by
         rw [hm4, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
           memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega),
           memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hHist; omega), hist3 h hh]⟩ run4
  have hF5 : MemAgreeOn frame s.mem s5.mem :=
    memAgreeOn_trans hF4 (memAgreeOn_mono (fun a ha => by
      refine ⟨ha.1, ha.2.1, ha.2.2.1, ?_, ?_, ?_, ?_, ha.2.2.2.2.1⟩ <;>
        (have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)) fr5)
  have hmwLt32 : maxWidth shape < 2 ^ 32 := by
    rw [maxWidth]
    rcases foldr_max_eq_zero_or_mem (shape.flatten.map (·.width)) with h0 | hm
    · rw [h0]; decide
    · obtain ⟨m, hm, heq⟩ := List.mem_map.mp hm
      rw [← heq]
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
      exact (hsh.matsOk k hk).2.1
  have hmoLt32 : maxOpeningsPerHeight fri.logBlowup shape < 2 ^ 32 := by
    rw [maxOpeningsPerHeight]
    rcases foldr_max_eq_zero_or_mem ((pointRefs fri.logBlowup shape).map fun p =>
      ((pointRefs fri.logBlowup shape).filter fun q => q.logHeight == p.logHeight).length) with h0 | hm
    · rw [h0]; decide
    · obtain ⟨p, _, heq⟩ := List.mem_map.mp hm
      rw [← heq]
      exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hsh.ptsCap
  have hdh32 : ∀ h ∈ distinctLogHeights fri.logBlowup shape, h ≤ 32 := fun h hh => by
    obtain ⟨m, hm, rfl⟩ := mem_distinctLogHeights.mp hh
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
    exact (hsh.matsOk k hk).1
  have hdhLen33 : (distinctLogHeights fri.logBlowup shape).length ≤ 33 := by
    have hgen : ∀ (B : Nat) (l : List Nat), l.Pairwise (· > ·) → (∀ x ∈ l, x < B) → l.length ≤ B := by
      intro B
      induction B with
      | zero =>
        intro l _ hlt
        cases l with
        | nil => exact Nat.le_refl 0
        | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
      | succ B ih =>
        intro l hpl hlt
        cases l with
        | nil => exact Nat.zero_le _
        | cons x xs =>
          rw [List.pairwise_cons] at hpl
          have := ih xs hpl.2 fun y hy => by have := hpl.1 y hy; have := hlt x List.mem_cons_self; omega
          simp; omega
    exact hgen 33 _ (distinctLogHeights_pairwise fri.logBlowup shape) fun x hx => by
      have := hdh32 x hx; omega
  have ht7_5 : s5.mem (t 7) = cell (maxWidth shape) := by
    rw [fr5 _ (by decide), hm4, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), mw3]
  -- 6. `12990 → 13116` (`p4_dh_done`)
  obtain ⟨f6, s6, hf6, hs6, p6, ⟨hne6, hfin6, hmwCap6, hmoCap6, ht5_6, ht6_6, hcum0_6, ht10_6, ht11_6, fr6⟩, run6⟩ :=
    exec_dhDone (fri := fri) (shape := shape) rom.failTrap rom.cAssertLt rom.cDhDone f5 s5 p5
      ⟨frame_congr_fri hF5 hfri, ht7_5, mo5, dhLen5, dh5, hmwLt32, hmoLt32, hdh32⟩ run5
  have hF6 : MemAgreeOn frame s.mem s6.mem :=
    memAgreeOn_trans hF5 (memAgreeOn_mono (fun a ha => by
      refine ⟨ha.1, ha.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega
      · have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega
      · have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega
      · have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega
      · have := ha.2.2.2.2.2.2.2.2.2; unfold Hop3ProdRam.maxFriRounds at *; omega) fr6)
  -- 7. `13116 → 13379` (`p4_fs_loop`)
  obtain ⟨f7, s7, hf7, hs7, p7, ⟨harCap7, ht6_7, har7, hcum7, fr7⟩, run7⟩ :=
    exec_fsLoop (fri := fri) (shape := shape) rom.failTrap rom.cAssertLt rom.cLtBool rom.cFsLoop f6 s6 p6
      ⟨frame_congr_fri hF6 hfri, hne6, hfin6, hdh32, ht5_6, ht6_6,
       (fr6 _ (by decide)).trans dhLen5, ht10_6, ht11_6, hcum0_6,
       fun i hi => (fr6 _ (by
         unfold Ram.ARG0 Ram.ARG1 t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.distH Hop3ProdRam.friCum
         omega)).trans (dh5 i hi)⟩ run6
  have hF7 : MemAgreeOn frame s.mem s7.mem :=
    memAgreeOn_trans hF6 (memAgreeOn_mono (fun a ha => by
      refine ⟨ha.1, ha.2.1, ha.2.2.1, ?_, ?_, ?_, ?_, ?_, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2⟩ <;>
        (have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)) fr7)
  -- 8. `13379 → 13385` (`p4_fs_done`)
  obtain ⟨f8, s8, hf8, hs8, p8, ⟨m8, _⟩, run8⟩ := exec_setCell (by decide) rom.cFsDone f7 s7 p7 trivial run7
  have hF8 : MemAgreeOn frame s.mem s8.mem := fun a ha => by
    have := ha.2.2.2.2.2.2.1
    rw [m8, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega), hF7 a ha]
  -- 9. `13385 → 13500` (`p4_hor_loop`)
  obtain ⟨f9, s9, hf9, hs9, p9, ⟨hH2R9, hOi9, fr9⟩, run9⟩ :=
    exec_horLoop (fri := fri) (shape := shape) rom.cHorLoop f8 s8 p8
      ⟨frame_congr_fri hF8 hfri, frame_congr_shape hF8 hsh, hne6, hfin6, harCap7,
       by rw [m8, memWrite_ne (by decide), fr7 _ (by decide), ht5_6],
       by rw [m8, memWrite_ne (by decide), ht6_7],
       by rw [m8, memWrite_same],
       fun i hi => by
         rw [m8, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega), hcum7 i hi]⟩ run8
  have hF9 : MemAgreeOn frame s.mem s9.mem :=
    memAgreeOn_trans hF8 (memAgreeOn_mono (fun a ha => by
      refine ⟨?_, ?_, ?_, ?_, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1⟩ <;>
        (have := ha.2.2.2.2.2.2.1; unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)) fr9)
  -- 10. `13500 → 13512` (`p4_hor_done`)
  obtain ⟨cHD1, cHD2⟩ := codeAt_split rom.cHorDone (n := 6) rfl
  obtain ⟨f10a, s10a, hf10a, hs10a, p10a, ⟨m10a, _⟩, run10a⟩ := exec_setCell (by decide) cHD1 f9 s9 p9 trivial run9
  obtain ⟨f10, s10, hf10, hs10, p10, ⟨m10, _⟩, run10⟩ := exec_setCell (by decide) cHD2 f10a s10a p10a trivial run10a
  have hm10 : s10.mem = memWrite (memWrite s9.mem (t 9) (cell 0)) (t 10) (cell 1) := by rw [m10, m10a]
  have hF10 : MemAgreeOn frame s.mem s10.mem := fun a ha => by
    have := ha.2.2.2.2.2.2.1
    rw [hm10, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega),
      memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega), hF9 a ha]
  have hLogMax32 : logMaxHeight fri.logBlowup shape ≤ 32 := by
    cases hdh : distinctLogHeights fri.logBlowup shape with
    | nil => exact absurd hdh (distinctLogHeights_ne_nil hne6)
    | cons hd tl =>
      have htall := distinctLogHeights_head_eq hdh
      have := hdh32 hd (by rw [hdh]; exact List.mem_cons_self)
      omega
  have hmlaPos : 0 < fri.maxLogArity := by have := hfri.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hKeepS10 : ∀ a, a ≠ t 9 → a ≠ t 10 → s10.mem a = s9.mem a := fun a h9 h10 => by
    rw [hm10, memWrite_ne h10, memWrite_ne h9]
  refine ⟨f10, s10, by omega, by omega, p10,
    ⟨frame_congr_fri hF10 hfri, frame_congr_shape hF10 hsh,
     ⟨hne6, hfin6, hmwCap6, hmoCap6, harCap7,
      scheduleValid_scheduleOfShape hmlaPos hne6 hfin6,
      by rw [hKeepS10 _ (by decide) (by decide), fr9 _ (by decide), m8, memWrite_ne (by decide), fr7 _ (by decide), ht5_6],
      by rw [hKeepS10 _ (by decide) (by decide), fr9 _ (by decide), m8, memWrite_ne (by decide), ht6_7],
      by rw [hKeepS10 _ (by decide) (by decide), fr9 _ (by decide), m8, memWrite_ne (by decide),
        fr7 _ (by decide), fr6 _ (by decide), ht7_5],
      by rw [hKeepS10 _ (by decide) (by decide), fr9 _ (by decide), m8, memWrite_ne (by decide),
        fr7 _ (by decide), fr6 _ (by decide), mo5],
      fun i hi => by
        rw [hKeepS10 _ (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega)
          (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega),
          fr9 _ (by
            unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR Hop3ProdRam.matOidxStart Hop3ProdRam.maxMats Hop3ProdRam.friArities Hop3ProdRam.maxFriRounds at *
            omega),
          m8, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friArities; omega), har7 i hi],
      fun i hi => by
        rw [hKeepS10 _ (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega)
          (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega),
          fr9 _ (by
            unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR Hop3ProdRam.matOidxStart Hop3ProdRam.maxMats Hop3ProdRam.friCum Hop3ProdRam.maxFriRounds at *
            omega),
          m8, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.friCum; omega), hcum7 i hi],
      fun r hr => by
        rw [hKeepS10 _ (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega)
          (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hToR; omega), hH2R9 r hr],
      fun m hm => by
        rw [hKeepS10 _ (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega)
          (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.matOidxStart; omega), hOi9 m hm],
      by rw [hm10, memWrite_ne (by decide), memWrite_same],
      by rw [hm10, memWrite_same]⟩,
     hF10⟩, run10⟩

/-- **Full Phase 4 FRI Schedule from `p4_cok_done` (`12728..13512`, `784` instrs):**
Includes the 6-instruction `t[9] := 0` prologue before `p4_hz_loop`. -/
theorem exec_friSchedule_from_cokDone {fri : FriParams} {shape : ClaimShape}
    (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 12728 13512
      (fun s => Hop3FriRamInv s.mem fri ∧ FriShapeRamInv s.mem fri shape)
      (fun s u =>
        Hop3FriRamInv u.mem fri ∧
        FriShapeRamInv u.mem fri shape ∧
        FriScheduleRamInv u.mem fri shape ∧
        MemAgreeOn frame s.mem u.mem) := by
  intro fuel s hp ⟨hfri, hsh⟩ run
  obtain ⟨f1, s1, hf1, hs1, p1, ⟨m1, _⟩, run1⟩ := exec_setCell (by decide) rom.cInitHz fuel s hp trivial run
  have hF1 : MemAgreeOn frame s.mem s1.mem := fun a ha => by
    have := ha.2.2.2.2.2.2.1
    rw [m1, memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase at *; omega)]
  obtain ⟨f2, s2, hf2, hs2, p2, ⟨hfri2, hsh2, hsch2, fr2⟩, run2⟩ :=
    exec_friSchedule rom f1 s1 p1
      ⟨frame_congr_fri hF1 hfri, frame_congr_shape hF1 hsh, by rw [m1, memWrite_same]⟩ run1
  exact ⟨f2, s2, by omega, by omega, p2, ⟨hfri2, hsh2, hsch2, memAgreeOn_trans hF1 fr2⟩, run2⟩

end StageProofs

end FriSched

/-! ## 7. Production ROM Validator & Capstone -/

/-- Decidable ROM validator for the Phase 4 FRI schedule section (`12728..13512`) and its
leaf arithmetic subroutines (`17823`, `20926`, `24868`). -/
def ProductionRom.checkFriSchedule (prog : Array VmInstr) : Bool :=
  checkAt prog 24868 [insMoviNat 0, { op := opHaltAccept }] &&
  checkAt prog 20926 (emitSubAssertU32Lt 24868) &&
  checkAt prog 17823 (emitSubH3U32LtBool 17823) &&
  checkAt prog 12728 FriSched.codeFromCokDone

theorem FriSched.checked {prog : Array VmInstr}
    (ok : ProductionRom.checkFriSchedule prog = true) : FriSched.Checked prog := by
  simp only [ProductionRom.checkFriSchedule, Bool.and_eq_true, checkAt_iff] at ok
  obtain ⟨⟨⟨cFail, cAss⟩, cLt⟩, cAll⟩ := ok
  have hFail : FailTrap prog 24868 := ⟨by simpa using cFail 0 (by decide), cFail 1 (by decide), by decide⟩
  have hsp : FriSched.codeFromCokDone =
      FriSched.initHzCode ++
      (FriSched.hzLoopCode ++
       (FriSched.hzDoneCode ++
        (FriSched.mscanCode ++
         (FriSched.mscanDoneCode ++
          (FriSched.dhLoopCode ++
           (FriSched.dhDoneCode ++
            (FriSched.fsLoopCode ++
             (FriSched.fsDoneCode ++
              (FriSched.horLoopCode ++ FriSched.horDoneCode))))))))) := by
    simp [FriSched.codeFromCokDone, FriSched.code, List.append_assoc]
  rw [hsp] at cAll
  have hL := FriSched.code_lengths
  obtain ⟨c0, r0⟩ := codeAt_split cAll hL.1
  obtain ⟨c1, r1⟩ := codeAt_split r0 hL.2.1
  obtain ⟨c2, r2⟩ := codeAt_split r1 hL.2.2.1
  obtain ⟨c3, r3⟩ := codeAt_split r2 hL.2.2.2.1
  obtain ⟨c4, r4⟩ := codeAt_split r3 hL.2.2.2.2.1
  obtain ⟨c5, r5⟩ := codeAt_split r4 hL.2.2.2.2.2.1
  obtain ⟨c6, r6⟩ := codeAt_split r5 hL.2.2.2.2.2.2.1
  obtain ⟨c7, r7⟩ := codeAt_split r6 hL.2.2.2.2.2.2.2.1
  obtain ⟨c8, r8⟩ := codeAt_split r7 hL.2.2.2.2.2.2.2.2.1
  obtain ⟨c9, c10⟩ := codeAt_split r8 hL.2.2.2.2.2.2.2.2.2.1
  exact ⟨hFail, cAss, cLt, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩

/-- End-to-end Phase 4 FRI schedule theorem from `ProductionRom.checkFriSchedule prog = true`. -/
theorem ProductionRom.friSchedule_ok {prog : Array VmInstr} {pubIo : PubIoMap}
    {memSize : Nat} {tape : VmTape} {fri : FriParams} {shape : ClaimShape}
    (ok : ProductionRom.checkFriSchedule prog = true) :
    ExecLeadsP prog pubIo memSize tape 12734 13512
      (fun s => Hop3FriRamInv s.mem fri ∧ FriSched.FriShapeRamInv s.mem fri shape ∧
        s.mem (FriSched.t 9) = FriSched.cell 0)
      (fun s u => Hop3FriRamInv u.mem fri ∧ FriSched.FriShapeRamInv u.mem fri shape ∧
        FriSched.FriScheduleRamInv u.mem fri shape ∧ MemAgreeOn FriSched.frame s.mem u.mem) :=
  FriSched.exec_friSchedule (FriSched.checked ok)

/-- End-to-end Phase 4 FRI schedule theorem starting at `p4_cok_done` (`12728..13512`). -/
theorem ProductionRom.friSchedule_from_cokDone_ok {prog : Array VmInstr} {pubIo : PubIoMap}
    {memSize : Nat} {tape : VmTape} {fri : FriParams} {shape : ClaimShape}
    (ok : ProductionRom.checkFriSchedule prog = true) :
    ExecLeadsP prog pubIo memSize tape 12728 13512
      (fun s => Hop3FriRamInv s.mem fri ∧ FriSched.FriShapeRamInv s.mem fri shape)
      (fun s u => Hop3FriRamInv u.mem fri ∧ FriSched.FriShapeRamInv u.mem fri shape ∧
        FriSched.FriScheduleRamInv u.mem fri shape ∧ MemAgreeOn FriSched.frame s.mem u.mem) :=
  FriSched.exec_friSchedule_from_cokDone (FriSched.checked ok)

/-! ## 8. Axiom Audit -/

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.FriSched.code_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FriSched.code_lengths

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.FriSched.matOidxPrefix_eq_levelOpenings_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FriSched.matOidxPrefix_eq_levelOpenings_prefix

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.FriSched.exec_friSchedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FriSched.exec_friSchedule

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.FriSched.exec_friSchedule_from_cokDone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FriSched.exec_friSchedule_from_cokDone

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.friSchedule_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.friSchedule_ok

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.friSchedule_from_cokDone_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.friSchedule_from_cokDone_ok

end Cryptix.CertiWHIR.Exec.Hop3Rom


