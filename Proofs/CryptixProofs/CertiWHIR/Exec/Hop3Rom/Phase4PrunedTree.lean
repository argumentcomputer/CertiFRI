import Mathlib.Data.Finset.Sort
import Cryptix.CertiFRI.P3.Pruned
import CryptixProofs.CertiFRI.P3.PrunedComplete

/-!
# Single-Root Binary Merkle DAG → Certified `Cryptix.CertiFRI.P3.prunedMmcs` Bridge

Pure combinatorial soundness bridge (zero Micro-VM code, reusable by both `v7InputMmcs`
and `v7FriMmcs` in `Hop 3`):

Any accepting single-root binary DAG trace produced by the `Hop 3` Micro-VM:
- `nUnique ≥ 1` leaves at level `0` with `idx u < 2 ^ top`,
- `nMerges` merges (`k0` two-child, `k1` left-child + right-sibling, `k2` right-child + left-sibling),
  consuming each non-root slot at most once (`used : false → true`) and maintaining `activeCnt`,
- final single-root check `activeCnt = 1`, `used rootSlot = false`, `lvl rootSlot = top`,
  `idx rootSlot = 0`, `dig rootSlot = root`,
- plus any query-to-leaf mapping `leafOfQuery` with matching leaf/injection digests,

uniquely determines every `(lvl, idx)` node in the DAG (`SingleRootDag.slot_unique`) and
constructs concrete `(proof : PrunedPaths D, paths : Array (List D))` accepted by
`Cryptix.CertiFRI.P3.prunedMmcs H` (`restorePaths = some paths ∧ Merkle.verifyOpenings = true`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.PrunedComplete

section PrunedTreeBridge

variable {T D : Type}

/-- One merge step in a `Hop 3` single-root binary Merkle DAG. -/
inductive DagMerge (D : Type) where
  | k0 (sa sb : Nat) : DagMerge D
  | k1 (sa : Nat) (sibRight : D) : DagMerge D
  | k2 (sa : Nat) (sibLeft : D) : DagMerge D

/-- Whether slot `s` is consumed as a child by merge `m`. -/
def DagMerge.isChild (s : Nat) : DagMerge D → Prop
  | .k0 sa sb => s = sa ∨ s = sb
  | .k1 sa _ => s = sa
  | .k2 sa _ => s = sa

/-- Pre-injection 2-to-1 compression digest produced by merge `m`. -/
def DagMerge.preDigest (H : MerkleHasher T D) (dig : Nat → D) : DagMerge D → D
  | .k0 sa sb => H.compress (dig sa) (dig sb)
  | .k1 sa sibR => H.compress (dig sa) sibR
  | .k2 sa sibL => H.compress sibL (dig sa)

/-- Structural validity of merge slot `p` (`nUnique ≤ p < nextSlot`). -/
def MergeNodeValid (H : MerkleHasher T D) (top : Nat)
    (lvl idx : Nat → Nat) (dig preDig : Nat → D)
    (used : Nat → Bool) (parentSlot : Nat → Nat) (p : Nat) : DagMerge D → Prop
  | .k0 sa sb =>
    sa < p ∧ sb < p ∧ sa ≠ sb ∧
    used sa = true ∧ used sb = true ∧
    parentSlot sa = p ∧ parentSlot sb = p ∧
    lvl sa < top ∧ lvl sb = lvl sa ∧ lvl p = lvl sa + 1 ∧
    idx sa % 2 = 0 ∧ idx sb = idx sa + 1 ∧ idx p = idx sa / 2 ∧
    preDig p = H.compress (dig sa) (dig sb)
  | .k1 sa sibR =>
    sa < p ∧ used sa = true ∧ parentSlot sa = p ∧
    lvl sa < top ∧ lvl p = lvl sa + 1 ∧
    idx sa % 2 = 0 ∧ idx p = idx sa / 2 ∧
    preDig p = H.compress (dig sa) sibR
  | .k2 sa sibL =>
    sa < p ∧ used sa = true ∧ parentSlot sa = p ∧
    lvl sa < top ∧ lvl p = lvl sa + 1 ∧
    idx sa % 2 = 1 ∧ idx p = idx sa / 2 ∧
    preDig p = H.compress sibL (dig sa)

/-- Incremental loop invariant for `Hop 3`'s single-root binary DAG loops
(shared by both `p4_immm_loop` and `p4_fmmm_loop`). -/
structure DagStepInv (H : MerkleHasher T D) (top nUnique nextSlot activeCnt : Nat)
    (lvl idx : Nat → Nat) (dig preDig : Nat → D)
    (mergeOf : Nat → DagMerge D) (used : Nat → Bool) (parentSlot : Nat → Nat) : Prop where
  nUnique_pos : 1 ≤ nUnique
  nUnique_le : nUnique ≤ nextSlot
  active_eq : activeCnt = (List.range nextSlot).countP (fun s => !used s)
  leaf_spec : ∀ s < nUnique, lvl s = 0 ∧ idx s < 2 ^ top
  lvl_le : ∀ s < nextSlot, lvl s ≤ top
  used_parent : ∀ s < nextSlot, used s = true →
    s < parentSlot s ∧ parentSlot s < nextSlot ∧ nUnique ≤ parentSlot s ∧
    (mergeOf (parentSlot s)).isChild s
  merge_valid : ∀ p, nUnique ≤ p → p < nextSlot →
    MergeNodeValid H top lvl idx dig preDig used parentSlot p (mergeOf p)

/-! ## 1. `countP` Bookkeeping & Incremental DAG Step Lemmas -/

private theorem countP_range_succ (n : Nat) (f : Nat → Bool) :
    (List.range (n + 1)).countP f = (List.range n).countP f + if f n then 1 else 0 := by
  rw [List.range_succ, List.countP_append, List.countP_singleton]

private theorem countP_range_congr (n : Nat) (f g : Nat → Bool)
    (h : ∀ s < n, f s = g s) :
    (List.range n).countP f = (List.range n).countP g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countP_range_succ, countP_range_succ, ih (fun s hs => h s (Nat.lt_succ_of_lt hs)),
        h n (Nat.lt_succ_self n)]

private theorem countP_range_all_true (n : Nat) (f : Nat → Bool) (h : ∀ s < n, f s = true) :
    (List.range n).countP f = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countP_range_succ, ih (fun s hs => h s (Nat.lt_succ_of_lt hs)), h n (Nat.lt_succ_self n)]
    simp

private theorem countP_range_flip_true (n a : Nat) (f : Nat → Bool)
    (ha : a < n) (hfa : f a = true) :
    (List.range n).countP (fun s => if s = a then false else f s) + 1 = (List.range n).countP f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [countP_range_succ, countP_range_succ]
    by_cases hna : n = a
    · subst hna
      simp only [↓reduceIte, hfa, Bool.false_eq_true]
      have hEq : (List.range n).countP (fun s => if s = n then false else f s) =
          (List.range n).countP f :=
        countP_range_congr n _ _ fun s hs => by simp [Nat.ne_of_lt hs]
      rw [hEq]
    · have ha' : a < n := by omega
      have hih := ih ha'
      simp only [hna, ↓reduceIte]
      omega

private theorem countP_range_eq_one_unique (n r : Nat) (f : Nat → Bool)
    (hr : r < n) (hfr : f r = true) (h1 : (List.range n).countP f = 1) :
    ∀ s < n, s ≠ r → f s = false := by
  have h0 : (List.range n).countP (fun s => if s = r then false else f s) = 0 := by
    have hfl := countP_range_flip_true n r f hr hfr
    omega
  intro s hs hne
  have hmem : s ∈ List.range n := List.mem_range.mpr hs
  have hall := (List.countP_eq_zero.mp h0) s hmem
  simpa [hne] using hall

/-- Initial DAG invariant right after reading `nUnique ≥ 1` leaves. -/
theorem dagStepInv_init {H : MerkleHasher T D} {top nUnique : Nat}
    {lvl idx : Nat → Nat} {dig preDig : Nat → D}
    {mergeOf : Nat → DagMerge D} {parentSlot : Nat → Nat}
    (hpos : 1 ≤ nUnique)
    (hleaf : ∀ s < nUnique, lvl s = 0 ∧ idx s < 2 ^ top) :
    DagStepInv H top nUnique nUnique nUnique lvl idx dig preDig mergeOf (fun _ => false) parentSlot where
  nUnique_pos := hpos
  nUnique_le := Nat.le_refl _
  active_eq := (countP_range_all_true nUnique (fun _ => true) (fun _ _ => rfl)).symm
  leaf_spec := hleaf
  lvl_le := fun s hs => by rw [(hleaf s hs).1]; exact Nat.zero_le _
  used_parent := fun _ _ h => absurd h (by decide)
  merge_valid := fun _ h1 h2 => by omega

private theorem mergeNodeValid_preserved {H : MerkleHasher T D} {top p : Nat}
    {lvl lvl' idx idx' : Nat → Nat} {dig dig' preDig preDig' : Nat → D}
    {used used' : Nat → Bool} {parentSlot parentSlot' : Nat → Nat} {m : DagMerge D}
    (hm : MergeNodeValid H top lvl idx dig preDig used parentSlot p m)
    (hLvl : ∀ s ≤ p, lvl' s = lvl s) (hIdx : ∀ s ≤ p, idx' s = idx s)
    (hDig : ∀ s < p, dig' s = dig s) (hPre : preDig' p = preDig p)
    (hUsed : ∀ s < p, used s = true → used' s = true)
    (hPar : ∀ s < p, used s = true → parentSlot' s = parentSlot s) :
    MergeNodeValid H top lvl' idx' dig' preDig' used' parentSlot' p m := by
  cases m with
  | k0 sa sb =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hm
    refine ⟨h1, h2, h3, hUsed sa h1 h4, hUsed sb h2 h5,
      (hPar sa h1 h4).trans h6, (hPar sb h2 h5).trans h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hLvl sa (Nat.le_of_lt h1)]; exact h8
    · rw [hLvl sb (Nat.le_of_lt h2), hLvl sa (Nat.le_of_lt h1)]; exact h9
    · rw [hLvl p (Nat.le_refl _), hLvl sa (Nat.le_of_lt h1)]; exact h10
    · rw [hIdx sa (Nat.le_of_lt h1)]; exact h11
    · rw [hIdx sb (Nat.le_of_lt h2), hIdx sa (Nat.le_of_lt h1)]; exact h12
    · rw [hIdx p (Nat.le_refl _), hIdx sa (Nat.le_of_lt h1)]; exact h13
    · rw [hPre, hDig sa h1, hDig sb h2]; exact h14
  | k1 sa sibR =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
    refine ⟨h1, hUsed sa h1 h2, (hPar sa h1 h2).trans h3, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hLvl sa (Nat.le_of_lt h1)]; exact h4
    · rw [hLvl p (Nat.le_refl _), hLvl sa (Nat.le_of_lt h1)]; exact h5
    · rw [hIdx sa (Nat.le_of_lt h1)]; exact h6
    · rw [hIdx p (Nat.le_refl _), hIdx sa (Nat.le_of_lt h1)]; exact h7
    · rw [hPre, hDig sa h1]; exact h8
  | k2 sa sibL =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
    refine ⟨h1, hUsed sa h1 h2, (hPar sa h1 h2).trans h3, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hLvl sa (Nat.le_of_lt h1)]; exact h4
    · rw [hLvl p (Nat.le_refl _), hLvl sa (Nat.le_of_lt h1)]; exact h5
    · rw [hIdx sa (Nat.le_of_lt h1)]; exact h6
    · rw [hIdx p (Nat.le_refl _), hIdx sa (Nat.le_of_lt h1)]; exact h7
    · rw [hPre, hDig sa h1]; exact h8

/-- Step lemma for a `k0` (two-child) merge at slot `nextSlot`. -/
theorem dagStepInv_k0 {H : MerkleHasher T D} {top nUnique nextSlot activeCnt sa sb : Nat}
    {lvl idx : Nat → Nat} {dig preDig : Nat → D}
    {mergeOf : Nat → DagMerge D} {used : Nat → Bool} {parentSlot : Nat → Nat}
    {newDig : D}
    (inv : DagStepInv H top nUnique nextSlot activeCnt lvl idx dig preDig mergeOf used parentSlot)
    (hsa : sa < nextSlot) (hsb : sb < nextSlot) (hne : sa ≠ sb)
    (hua : used sa = false) (hub : used sb = false)
    (hlvlA : lvl sa < top) (hlvlB : lvl sb = lvl sa)
    (hidxEven : idx sa % 2 = 0) (hidxB : idx sb = idx sa + 1) :
    2 ≤ activeCnt ∧
    DagStepInv H top nUnique (nextSlot + 1) (activeCnt - 1)
      (fun s => if s = nextSlot then lvl sa + 1 else lvl s)
      (fun s => if s = nextSlot then idx sa / 2 else idx s)
      (fun s => if s = nextSlot then newDig else dig s)
      (fun s => if s = nextSlot then H.compress (dig sa) (dig sb) else preDig s)
      (fun s => if s = nextSlot then .k0 sa sb else mergeOf s)
      (fun s => if s = nextSlot then false else if s = sa ∨ s = sb then true else used s)
      (fun s => if s = sa ∨ s = sb then nextSlot else parentSlot s) := by
  set used' : Nat → Bool :=
    fun s => if s = nextSlot then false else if s = sa ∨ s = sb then true else used s
  have h1 := countP_range_flip_true nextSlot sa (fun s => !used s) hsa (by simp [hua])
  have h2 := countP_range_flip_true nextSlot sb
    (fun s => if s = sa then false else !used s) hsb (by simp [hne.symm, hub])
  have hcnt_eq : (List.range nextSlot).countP (fun s => !used' s) =
      (List.range nextSlot).countP (fun s => if s = sb then false else if s = sa then false else !used s) := by
    apply countP_range_congr
    intro s hs
    have hsn : s ≠ nextSlot := Nat.ne_of_lt hs
    by_cases hsa' : s = sa
    · subst hsa'; simp [used', hsn, hne]
    · by_cases hsb' : s = sb
      · subst hsb'; simp [used', hsn]
      · simp [used', hsn, hsa', hsb']
  have hge2 : 2 ≤ activeCnt := by rw [inv.active_eq]; omega
  refine ⟨hge2, ?_⟩
  refine
    { nUnique_pos := inv.nUnique_pos
      nUnique_le := Nat.le_trans inv.nUnique_le (Nat.le_succ _)
      active_eq := ?_
      leaf_spec := fun s hs => by
        have hsn : s ≠ nextSlot := by have := inv.nUnique_le; omega
        simpa [hsn] using inv.leaf_spec s hs
      lvl_le := fun s hs => by
        by_cases hsn : s = nextSlot
        · subst hsn; simp; omega
        · simp [hsn]; exact inv.lvl_le s (by omega)
      used_parent := ?_
      merge_valid := ?_ }
  · rw [countP_range_succ, hcnt_eq]
    have hnew : (!used' nextSlot) = true := by simp [used']
    rw [hnew, inv.active_eq]
    simp only [↓reduceIte]
    omega
  · intro s hs hus
    by_cases hsn : s = nextSlot
    · subst hsn; simp [used'] at hus
    · by_cases hchild : s = sa ∨ s = sb
      · simp only [hchild, ↓reduceIte]
        refine ⟨by omega, Nat.lt_succ_self _, inv.nUnique_le, ?_⟩
        simpa [DagMerge.isChild] using hchild
      · have hus0 : used s = true := by simpa [used', hsn, hchild] using hus
        obtain ⟨hp1, hp2, hp3, hp4⟩ := inv.used_parent s (by omega) hus0
        simp only [hchild, ↓reduceIte]
        have hpne : parentSlot s ≠ nextSlot := Nat.ne_of_lt hp2
        exact ⟨hp1, Nat.lt_succ_of_lt hp2, hp3, by simpa [hpne] using hp4⟩
  · intro p hpLo hpHi
    by_cases hpn : p = nextSlot
    · subst hpn
      simp only [↓reduceIte, MergeNodeValid]
      refine ⟨hsa, hsb, hne,
        by simp [used', Nat.ne_of_lt hsa], by simp [used', Nat.ne_of_lt hsb],
        by simp, by simp,
        by simp [Nat.ne_of_lt hsa, hlvlA],
        by simp [Nat.ne_of_lt hsa, Nat.ne_of_lt hsb, hlvlB],
        by simp [Nat.ne_of_lt hsa],
        by simp [Nat.ne_of_lt hsa, hidxEven],
        by simp [Nat.ne_of_lt hsa, Nat.ne_of_lt hsb, hidxB],
        by simp [Nat.ne_of_lt hsa],
        by simp [Nat.ne_of_lt hsa, Nat.ne_of_lt hsb]⟩
    · have hpLt : p < nextSlot := by omega
      simp only [hpn, ↓reduceIte]
      refine mergeNodeValid_preserved (inv.merge_valid p hpLo hpLt)
        (fun s hs => by simp [show s ≠ nextSlot by omega])
        (fun s hs => by simp [show s ≠ nextSlot by omega])
        (fun s hs => by simp [show s ≠ nextSlot by omega])
        (by simp [hpn])
        (fun s hs hus => by
          have hsn : s ≠ nextSlot := by omega
          by_cases hc : s = sa ∨ s = sb
          · simp [used', hsn, hc]
          · simp [used', hsn, hus])
        (fun s hs hus => by
          have hneA : s ≠ sa := fun h => by subst h; rw [hua] at hus; exact Bool.false_ne_true hus
          have hneB : s ≠ sb := fun h => by subst h; rw [hub] at hus; exact Bool.false_ne_true hus
          simp [hneA, hneB])

/-- Step lemma for a `k1` (left child + right sibling) merge at slot `nextSlot`. -/
theorem dagStepInv_k1 {H : MerkleHasher T D} {top nUnique nextSlot activeCnt sa : Nat}
    {lvl idx : Nat → Nat} {dig preDig : Nat → D}
    {mergeOf : Nat → DagMerge D} {used : Nat → Bool} {parentSlot : Nat → Nat}
    {sibR newDig : D}
    (inv : DagStepInv H top nUnique nextSlot activeCnt lvl idx dig preDig mergeOf used parentSlot)
    (hsa : sa < nextSlot) (hua : used sa = false)
    (hlvlA : lvl sa < top) (hidxEven : idx sa % 2 = 0) :
    DagStepInv H top nUnique (nextSlot + 1) activeCnt
      (fun s => if s = nextSlot then lvl sa + 1 else lvl s)
      (fun s => if s = nextSlot then idx sa / 2 else idx s)
      (fun s => if s = nextSlot then newDig else dig s)
      (fun s => if s = nextSlot then H.compress (dig sa) sibR else preDig s)
      (fun s => if s = nextSlot then .k1 sa sibR else mergeOf s)
      (fun s => if s = nextSlot then false else if s = sa then true else used s)
      (fun s => if s = sa then nextSlot else parentSlot s) := by
  set used' : Nat → Bool :=
    fun s => if s = nextSlot then false else if s = sa then true else used s
  have h1 := countP_range_flip_true nextSlot sa (fun s => !used s) hsa (by simp [hua])
  have hcnt_eq : (List.range nextSlot).countP (fun s => !used' s) =
      (List.range nextSlot).countP (fun s => if s = sa then false else !used s) := by
    apply countP_range_congr
    intro s hs
    have hsn : s ≠ nextSlot := Nat.ne_of_lt hs
    by_cases hsa' : s = sa
    · subst hsa'; simp [used', hsn]
    · simp [used', hsn, hsa']
  refine
    { nUnique_pos := inv.nUnique_pos
      nUnique_le := Nat.le_trans inv.nUnique_le (Nat.le_succ _)
      active_eq := ?_
      leaf_spec := fun s hs => by
        have hsn : s ≠ nextSlot := by have := inv.nUnique_le; omega
        simpa [hsn] using inv.leaf_spec s hs
      lvl_le := fun s hs => by
        by_cases hsn : s = nextSlot
        · subst hsn; simp; omega
        · simp [hsn]; exact inv.lvl_le s (by omega)
      used_parent := ?_
      merge_valid := ?_ }
  · rw [countP_range_succ, hcnt_eq]
    have hnew : (!used' nextSlot) = true := by simp [used']
    rw [hnew, inv.active_eq]
    simp only [↓reduceIte]
    omega
  · intro s hs hus
    by_cases hsn : s = nextSlot
    · subst hsn; simp [used'] at hus
    · by_cases hchild : s = sa
      · subst hchild
        simp only [↓reduceIte]
        exact ⟨hsa, Nat.lt_succ_self _, inv.nUnique_le, by simp [DagMerge.isChild]⟩
      · have hus0 : used s = true := by simpa [used', hsn, hchild] using hus
        obtain ⟨hp1, hp2, hp3, hp4⟩ := inv.used_parent s (by omega) hus0
        simp only [hchild, ↓reduceIte]
        have hpne : parentSlot s ≠ nextSlot := Nat.ne_of_lt hp2
        exact ⟨hp1, Nat.lt_succ_of_lt hp2, hp3, by simpa [hpne] using hp4⟩
  · intro p hpLo hpHi
    by_cases hpn : p = nextSlot
    · subst hpn
      simp only [↓reduceIte, MergeNodeValid]
      refine ⟨hsa, by simp [used', Nat.ne_of_lt hsa], by simp,
        by simp [Nat.ne_of_lt hsa, hlvlA], by simp [Nat.ne_of_lt hsa],
        by simp [Nat.ne_of_lt hsa, hidxEven], by simp [Nat.ne_of_lt hsa],
        by simp [Nat.ne_of_lt hsa]⟩
    · have hpLt : p < nextSlot := by omega
      simp only [hpn, ↓reduceIte]
      refine mergeNodeValid_preserved (inv.merge_valid p hpLo hpLt)
        (fun s hs => by simp [show s ≠ nextSlot by omega])
        (fun s hs => by simp [show s ≠ nextSlot by omega])
        (fun s hs => by simp [show s ≠ nextSlot by omega])
        (by simp [hpn])
        (fun s hs hus => by
          have hsn : s ≠ nextSlot := by omega
          by_cases hc : s = sa
          · subst hc; simp [used', Nat.ne_of_lt hsa]
          · simp [used', hsn, hus])
        (fun s hs hus => by
          have hneA : s ≠ sa := fun h => by subst h; rw [hua] at hus; exact Bool.false_ne_true hus
          simp [hneA])

/-- Step lemma for a `k2` (right child + left sibling) merge at slot `nextSlot`. -/
theorem dagStepInv_k2 {H : MerkleHasher T D} {top nUnique nextSlot activeCnt sa : Nat}
    {lvl idx : Nat → Nat} {dig preDig : Nat → D}
    {mergeOf : Nat → DagMerge D} {used : Nat → Bool} {parentSlot : Nat → Nat}
    {sibL newDig : D}
    (inv : DagStepInv H top nUnique nextSlot activeCnt lvl idx dig preDig mergeOf used parentSlot)
    (hsa : sa < nextSlot) (hua : used sa = false)
    (hlvlA : lvl sa < top) (hidxOdd : idx sa % 2 = 1) :
    DagStepInv H top nUnique (nextSlot + 1) activeCnt
      (fun s => if s = nextSlot then lvl sa + 1 else lvl s)
      (fun s => if s = nextSlot then idx sa / 2 else idx s)
      (fun s => if s = nextSlot then newDig else dig s)
      (fun s => if s = nextSlot then H.compress sibL (dig sa) else preDig s)
      (fun s => if s = nextSlot then .k2 sa sibL else mergeOf s)
      (fun s => if s = nextSlot then false else if s = sa then true else used s)
      (fun s => if s = sa then nextSlot else parentSlot s) := by
  set used' : Nat → Bool :=
    fun s => if s = nextSlot then false else if s = sa then true else used s
  have h1 := countP_range_flip_true nextSlot sa (fun s => !used s) hsa (by simp [hua])
  have hcnt_eq : (List.range nextSlot).countP (fun s => !used' s) =
      (List.range nextSlot).countP (fun s => if s = sa then false else !used s) := by
    apply countP_range_congr
    intro s hs
    have hsn : s ≠ nextSlot := Nat.ne_of_lt hs
    by_cases hsa' : s = sa
    · subst hsa'; simp [used', hsn]
    · simp [used', hsn, hsa']
  refine
    { nUnique_pos := inv.nUnique_pos
      nUnique_le := Nat.le_trans inv.nUnique_le (Nat.le_succ _)
      active_eq := ?_
      leaf_spec := fun s hs => by
        have hsn : s ≠ nextSlot := by have := inv.nUnique_le; omega
        simpa [hsn] using inv.leaf_spec s hs
      lvl_le := fun s hs => by
        by_cases hsn : s = nextSlot
        · subst hsn; simp; omega
        · simp [hsn]; exact inv.lvl_le s (by omega)
      used_parent := ?_
      merge_valid := ?_ }
  · rw [countP_range_succ, hcnt_eq]
    have hnew : (!used' nextSlot) = true := by simp [used']
    rw [hnew, inv.active_eq]
    simp only [↓reduceIte]
    omega
  · intro s hs hus
    by_cases hsn : s = nextSlot
    · subst hsn; simp [used'] at hus
    · by_cases hchild : s = sa
      · subst hchild
        simp only [↓reduceIte]
        exact ⟨hsa, Nat.lt_succ_self _, inv.nUnique_le, by simp [DagMerge.isChild]⟩
      · have hus0 : used s = true := by simpa [used', hsn, hchild] using hus
        obtain ⟨hp1, hp2, hp3, hp4⟩ := inv.used_parent s (by omega) hus0
        simp only [hchild, ↓reduceIte]
        have hpne : parentSlot s ≠ nextSlot := Nat.ne_of_lt hp2
        exact ⟨hp1, Nat.lt_succ_of_lt hp2, hp3, by simpa [hpne] using hp4⟩
  · intro p hpLo hpHi
    by_cases hpn : p = nextSlot
    · subst hpn
      simp only [↓reduceIte, MergeNodeValid]
      refine ⟨hsa, by simp [used', Nat.ne_of_lt hsa], by simp,
        by simp [Nat.ne_of_lt hsa, hlvlA], by simp [Nat.ne_of_lt hsa],
        by simp [Nat.ne_of_lt hsa, hidxOdd], by simp [Nat.ne_of_lt hsa],
        by simp [Nat.ne_of_lt hsa]⟩
    · have hpLt : p < nextSlot := by omega
      simp only [hpn, ↓reduceIte]
      refine mergeNodeValid_preserved (inv.merge_valid p hpLo hpLt)
        (fun s hs => by simp [show s ≠ nextSlot by omega])
        (fun s hs => by simp [show s ≠ nextSlot by omega])
        (fun s hs => by simp [show s ≠ nextSlot by omega])
        (by simp [hpn])
        (fun s hs hus => by
          have hsn : s ≠ nextSlot := by omega
          by_cases hc : s = sa
          · subst hc; simp [used', Nat.ne_of_lt hsa]
          · simp [used', hsn, hus])
        (fun s hs hus => by
          have hneA : s ≠ sa := fun h => by subst h; rw [hua] at hus; exact Bool.false_ne_true hus
          simp [hneA])

/-! ## 2. Finalized Single-Root DAG & Uniqueness Theorem -/

/-- A finalized single-root binary DAG authenticated to `root : D` at level `top`. -/
structure SingleRootDag (H : MerkleHasher T D) (top : Nat) (root : D) where
  nUnique : Nat
  nNodes : Nat
  rootSlot : Nat
  lvl : Nat → Nat
  idx : Nat → Nat
  dig : Nat → D
  preDig : Nat → D
  mergeOf : Nat → DagMerge D
  used : Nat → Bool
  parentSlot : Nat → Nat
  step : DagStepInv H top nUnique nNodes 1 lvl idx dig preDig mergeOf used parentSlot
  root_lt : rootSlot < nNodes
  root_unused : used rootSlot = false
  root_lvl : lvl rootSlot = top
  root_idx : idx rootSlot = 0
  root_dig : dig rootSlot = root

namespace SingleRootDag

variable {H : MerkleHasher T D} {top : Nat} {root : D}

/-- Every non-root slot in a finalized single-root DAG was consumed (`used s = true`). -/
theorem used_of_ne_root (dag : SingleRootDag H top root) {s : Nat}
    (hs : s < dag.nNodes) (hne : s ≠ dag.rootSlot) : dag.used s = true := by
  have hfalse := countP_range_eq_one_unique dag.nNodes dag.rootSlot (fun i => !dag.used i)
    dag.root_lt (by simp [dag.root_unused]) dag.step.active_eq.symm s hs hne
  simpa using hfalse

/-- Every used slot has `lvl s < top`, `lvl (parent s) = lvl s + 1`, and
`idx (parent s) = idx s / 2`. -/
theorem parent_spec_of_used (dag : SingleRootDag H top root) {s : Nat}
    (hs : s < dag.nNodes) (hu : dag.used s = true) :
    s < dag.parentSlot s ∧ dag.parentSlot s < dag.nNodes ∧
    dag.lvl s < top ∧ dag.lvl (dag.parentSlot s) = dag.lvl s + 1 ∧
    dag.idx (dag.parentSlot s) = dag.idx s / 2 := by
  obtain ⟨h1, h2, h3, hchild⟩ := dag.step.used_parent s hs hu
  have hmv := dag.step.merge_valid (dag.parentSlot s) h3 h2
  cases hm : dag.mergeOf (dag.parentSlot s) with
  | k0 sa sb =>
    rw [hm] at hchild hmv
    obtain ⟨_, _, _, _, _, _, _, hlA, hlB, hlP, hiEven, hiB, hiP, _⟩ := hmv
    rcases hchild with rfl | rfl
    · exact ⟨h1, h2, hlA, hlP, hiP⟩
    · exact ⟨h1, h2, by omega, by omega, by omega⟩
  | k1 sa sibR =>
    rw [hm] at hchild hmv
    have hEq : s = sa := hchild
    subst hEq
    obtain ⟨_, _, _, hlA, hlP, _, hiP, _⟩ := hmv
    exact ⟨h1, h2, hlA, hlP, hiP⟩
  | k2 sa sibL =>
    rw [hm] at hchild hmv
    have hEq : s = sa := hchild
    subst hEq
    obtain ⟨_, _, _, hlA, hlP, _, hiP, _⟩ := hmv
    exact ⟨h1, h2, hlA, hlP, hiP⟩

/-- The root is the unique slot at level `top`. -/
theorem eq_root_of_lvl_top (dag : SingleRootDag H top root) {s : Nat}
    (hs : s < dag.nNodes) (hl : dag.lvl s = top) : s = dag.rootSlot := by
  by_contra hne
  have hu := dag.used_of_ne_root hs hne
  have hlt := (dag.parent_spec_of_used hs hu).2.2.1
  omega

/-- Two used slots with the same parent and the same `idx` are equal. -/
theorem eq_of_same_parent_idx (dag : SingleRootDag H top root) {s1 s2 : Nat}
    (hs1 : s1 < dag.nNodes) (hs2 : s2 < dag.nNodes)
    (hu1 : dag.used s1 = true) (hu2 : dag.used s2 = true)
    (hp : dag.parentSlot s1 = dag.parentSlot s2) (hi : dag.idx s1 = dag.idx s2) :
    s1 = s2 := by
  obtain ⟨_, hpLt, hpLo, hc1⟩ := dag.step.used_parent s1 hs1 hu1
  obtain ⟨_, _, _, hc2⟩ := dag.step.used_parent s2 hs2 hu2
  rw [← hp] at hc2
  have hmv := dag.step.merge_valid (dag.parentSlot s1) hpLo hpLt
  cases hm : dag.mergeOf (dag.parentSlot s1) with
  | k0 sa sb =>
    rw [hm] at hc1 hc2 hmv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hEven, hB, _, _⟩ := hmv
    rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
    · rfl
    · omega
    · omega
    · rfl
  | k1 sa _ =>
    rw [hm] at hc1 hc2
    exact hc1.trans hc2.symm
  | k2 sa _ =>
    rw [hm] at hc1 hc2
    exact hc1.trans hc2.symm

/-- **Tree Uniqueness Theorem:** in any finalized single-root binary DAG,
`(lvl, idx)` uniquely determines the slot! -/
theorem slot_unique (dag : SingleRootDag H top root) :
    ∀ {s1 s2 : Nat}, s1 < dag.nNodes → s2 < dag.nNodes →
      dag.lvl s1 = dag.lvl s2 → dag.idx s1 = dag.idx s2 → s1 = s2 := by
  suffices h : ∀ (d : Nat) {s1 s2 : Nat}, s1 < dag.nNodes → s2 < dag.nNodes →
      top - dag.lvl s1 = d → dag.lvl s1 = dag.lvl s2 → dag.idx s1 = dag.idx s2 → s1 = s2 by
    intro s1 s2 hs1 hs2 hl hi
    exact h (top - dag.lvl s1) hs1 hs2 rfl hl hi
  intro d
  induction d with
  | zero =>
    intro s1 s2 hs1 hs2 hd hl _
    have hle1 := dag.step.lvl_le s1 hs1
    have ht1 : dag.lvl s1 = top := by omega
    have ht2 : dag.lvl s2 = top := by omega
    exact (dag.eq_root_of_lvl_top hs1 ht1).trans (dag.eq_root_of_lvl_top hs2 ht2).symm
  | succ d ih =>
    intro s1 s2 hs1 hs2 hd hl hi
    have hlt1 : dag.lvl s1 < top := by omega
    have hne1 : s1 ≠ dag.rootSlot := fun h => by subst h; rw [dag.root_lvl] at hlt1; omega
    have hne2 : s2 ≠ dag.rootSlot := fun h => by subst h; rw [dag.root_lvl] at hl; omega
    have hu1 := dag.used_of_ne_root hs1 hne1
    have hu2 := dag.used_of_ne_root hs2 hne2
    obtain ⟨_, hp1Lt, _, hl1, hi1⟩ := dag.parent_spec_of_used hs1 hu1
    obtain ⟨_, hp2Lt, _, hl2, hi2⟩ := dag.parent_spec_of_used hs2 hu2
    have hpeq : dag.parentSlot s1 = dag.parentSlot s2 :=
      ih hp1Lt hp2Lt (by omega) (by omega) (by rw [hi1, hi2, hi])
    exact dag.eq_of_same_parent_idx hs1 hs2 hu1 hu2 hpeq hi

/-- Walk `k` parent edges upward from slot `s`. -/
def anc (dag : SingleRootDag H top root) (s : Nat) : Nat → Nat
  | 0 => s
  | k + 1 => dag.parentSlot (dag.anc s k)

theorem anc_spec (dag : SingleRootDag H top root) {s : Nat} (hs : s < dag.nNodes) :
    ∀ k, dag.lvl s + k ≤ top →
      dag.anc s k < dag.nNodes ∧
      dag.lvl (dag.anc s k) = dag.lvl s + k ∧
      dag.idx (dag.anc s k) = dag.idx s >>> k
  | 0, _ => ⟨hs, rfl, by simp [anc]⟩
  | k + 1, hk => by
    obtain ⟨haLt, haLvl, haIdx⟩ := dag.anc_spec hs k (by omega)
    have hne : dag.anc s k ≠ dag.rootSlot := fun h => by
      rw [h, dag.root_lvl] at haLvl; omega
    have hu := dag.used_of_ne_root haLt hne
    obtain ⟨_, hpLt, _, hpLvl, hpIdx⟩ := dag.parent_spec_of_used haLt hu
    refine ⟨hpLt, by simp only [anc, hpLvl, haLvl]; omega, ?_⟩
    simp only [anc, hpIdx, haIdx, Nat.shiftRight_succ]

theorem anc_eq_root (dag : SingleRootDag H top root) {s k : Nat}
    (hs : s < dag.nNodes) (hk : dag.lvl s + k = top) :
    dag.anc s k = dag.rootSlot := by
  obtain ⟨haLt, haLvl, _⟩ := dag.anc_spec hs k (Nat.le_of_eq hk)
  exact dag.eq_root_of_lvl_top haLt (haLvl.trans hk)

/-- The sibling digest paired with a consumed slot `s` at `parentSlot s`. -/
def sibDigest (dag : SingleRootDag H top root) (s : Nat) : D :=
  match dag.mergeOf (dag.parentSlot s) with
  | .k0 sa sb => if s = sa then dag.dig sb else dag.dig sa
  | .k1 _ sibR => sibR
  | .k2 _ sibL => sibL

theorem parent_sibDigest (dag : SingleRootDag H top root) {s : Nat}
    (hs : s < dag.nNodes) (hu : dag.used s = true) :
    Merkle.parent H (dag.idx s) (dag.dig s) (dag.sibDigest s) =
      dag.preDig (dag.parentSlot s) := by
  obtain ⟨_, hpLt, hpLo, hc⟩ := dag.step.used_parent s hs hu
  have hmv := dag.step.merge_valid (dag.parentSlot s) hpLo hpLt
  unfold sibDigest Merkle.parent
  cases hm : dag.mergeOf (dag.parentSlot s) with
  | k0 sa sb =>
    rw [hm] at hc hmv
    obtain ⟨_, _, hne, _, _, _, _, _, _, _, hEven, hB, _, hPre⟩ := hmv
    rcases hc with rfl | rfl
    · simp only [↓reduceIte, hEven, hPre]
    · have hOdd : dag.idx s % 2 ≠ 0 := by omega
      simp only [hne.symm, ↓reduceIte, hOdd, hPre]
  | k1 sa sibR =>
    rw [hm] at hc hmv
    have hEq : s = sa := hc
    subst hEq
    obtain ⟨_, _, _, _, _, hEven, _, hPre⟩ := hmv
    simp only [hEven, ↓reduceIte, hPre]
  | k2 sa sibL =>
    rw [hm] at hc hmv
    have hEq : s = sa := hc
    subst hEq
    obtain ⟨_, _, _, _, _, hOdd, _, hPre⟩ := hmv
    have hNe0 : dag.idx s % 2 ≠ 0 := by omega
    simp only [hNe0, ↓reduceIte, hPre]

private theorem xor_one_invol (j : Nat) : (j ^^^ 1) ^^^ 1 = j := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp [Nat.testBit_xor]

theorem sibDigest_eq_of_slot (dag : SingleRootDag H top root) {s t : Nat}
    (hs : s < dag.nNodes) (ht : t < dag.nNodes) (hu : dag.used s = true)
    (hl : dag.lvl t = dag.lvl s) (hi : dag.idx t = dag.idx s ^^^ 1) :
    dag.parentSlot t = dag.parentSlot s ∧ dag.sibDigest s = dag.dig t := by
  have hlt : dag.lvl s < top := (dag.parent_spec_of_used hs hu).2.2.1
  have hnet : t ≠ dag.rootSlot := fun h => by subst h; rw [dag.root_lvl] at hl; omega
  have hut := dag.used_of_ne_root ht hnet
  obtain ⟨_, hpsLt, hpsLo, hcs⟩ := dag.step.used_parent s hs hu
  obtain ⟨_, hptLt, _, hct⟩ := dag.step.used_parent t ht hut
  obtain ⟨_, _, _, hlps, hips⟩ := dag.parent_spec_of_used hs hu
  obtain ⟨_, _, _, hlpt, hipt⟩ := dag.parent_spec_of_used ht hut
  have hpEq : dag.parentSlot t = dag.parentSlot s :=
    dag.slot_unique hptLt hpsLt (by omega)
      (by rw [hipt, hips, hi, xor_one_div_two])
  refine ⟨hpEq, ?_⟩
  rw [hpEq] at hct
  have hmv := dag.step.merge_valid (dag.parentSlot s) hpsLo hpsLt
  have hdiv := xor_one_div_two (dag.idx s)
  have hmod := xor_one_mod_two (dag.idx s)
  unfold sibDigest
  cases hm : dag.mergeOf (dag.parentSlot s) with
  | k0 sa sb =>
    rw [hm] at hcs hct hmv
    obtain ⟨_, _, hne, _, _, _, _, _, _, _, hEven, hB, _, _⟩ := hmv
    rcases hcs with rfl | rfl
    · rcases hct with rfl | rfl
      · omega
      · simp
    · rcases hct with rfl | rfl
      · simp [hne.symm]
      · omega
  | k1 sa _ =>
    rw [hm] at hcs hct
    have hst : s = t := hcs.trans hct.symm
    subst hst; omega
  | k2 sa _ =>
    rw [hm] at hcs hct
    have hst : s = t := hcs.trans hct.symm
    subst hst; omega

/-- Look up the unique slot at `(L, j)` if present in the DAG. -/
def slotAt (dag : SingleRootDag H top root) (L j : Nat) : Option Nat :=
  (List.range dag.nNodes).find? fun s => dag.lvl s == L && dag.idx s == j

theorem slotAt_some_spec (dag : SingleRootDag H top root) {L j s : Nat}
    (h : dag.slotAt L j = some s) :
    s < dag.nNodes ∧ dag.lvl s = L ∧ dag.idx s = j := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  exact ⟨List.mem_range.mp hmem, hpred.1, hpred.2⟩

theorem slotAt_eq_some (dag : SingleRootDag H top root) {s : Nat} (hs : s < dag.nNodes) :
    dag.slotAt (dag.lvl s) (dag.idx s) = some s := by
  cases h : dag.slotAt (dag.lvl s) (dag.idx s) with
  | none =>
    have hnone := List.find?_eq_none.mp h s (List.mem_range.mpr hs)
    simp at hnone
  | some s' =>
    obtain ⟨hs', hl', hi'⟩ := dag.slotAt_some_spec h
    have heq := dag.slot_unique hs' hs hl' hi'
    subst heq; rfl

/-- Total digest oracle over `(g, j)` (layer of log-height `g`, node index `j`):
returns `dig s` for every node in the DAG and `sibDigest s` for every missing
sibling of a DAG node! -/
def nodeDig (dag : SingleRootDag H top root) (g j : Nat) : D :=
  match dag.slotAt (top - g) j with
  | some s => dag.dig s
  | none =>
    match dag.slotAt (top - g) (j ^^^ 1) with
    | some s => dag.sibDigest s
    | none => root

theorem nodeDig_of_slot (dag : SingleRootDag H top root) {s g : Nat}
    (hs : s < dag.nNodes) (hl : dag.lvl s = top - g) :
    dag.nodeDig g (dag.idx s) = dag.dig s := by
  unfold nodeDig
  rw [← hl, dag.slotAt_eq_some hs]

theorem nodeDig_sib_of_slot (dag : SingleRootDag H top root) {s g : Nat}
    (hs : s < dag.nNodes) (hg : g < top) (hl : dag.lvl s = top - (g + 1)) :
    dag.nodeDig (g + 1) (dag.idx s ^^^ 1) = dag.sibDigest s := by
  have hlt : dag.lvl s < top := by omega
  have hne : s ≠ dag.rootSlot := fun h => by subst h; rw [dag.root_lvl] at hlt; omega
  have hu := dag.used_of_ne_root hs hne
  unfold nodeDig
  cases h : dag.slotAt (top - (g + 1)) (dag.idx s ^^^ 1) with
  | some t =>
    obtain ⟨ht, hlt', hit'⟩ := dag.slotAt_some_spec h
    exact (dag.sibDigest_eq_of_slot hs ht hu (hlt'.trans hl.symm) hit').2.symm
  | none =>
    rw [xor_one_invol, ← hl, dag.slotAt_eq_some hs]

/-- Full length-`top` authentication path for leaf index `i` (leaf level first). -/
def pathOf (dag : SingleRootDag H top root) (i : Nat) : List D :=
  List.ofFn (n := top) fun k => dag.nodeDig (top - k.val) ((i >>> k.val) ^^^ 1)

theorem length_pathOf (dag : SingleRootDag H top root) (i : Nat) :
    (dag.pathOf i).length = top := by
  simp [pathOf]

theorem getElem_pathOf (dag : SingleRootDag H top root) (i k : Nat) (hk : k < top) :
    (dag.pathOf i)[k]'(by rw [length_pathOf]; exact hk) =
      dag.nodeDig (top - k) ((i >>> k) ^^^ 1) := by
  simp [pathOf]

theorem take_pathOf (dag : SingleRootDag H top root) {g : Nat} (hg : g < top) (i : Nat) :
    (dag.pathOf i).take (top - g) =
      (dag.pathOf i).take (top - (g + 1)) ++
        [dag.nodeDig (g + 1) ((i >>> (top - (g + 1))) ^^^ 1)] := by
  have hk : top - (g + 1) < top := by omega
  rw [show top - g = top - (g + 1) + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem (by rw [length_pathOf]; exact hk),
      getElem_pathOf _ _ _ hk, show top - (top - (g + 1)) = g + 1 by omega]
  rfl

/-! ## 3. Pruned Proof Construction, `restorePaths`, & `Merkle.verifyOpenings` -/

/-- Missing siblings walked bottom-up from an arbitrary digest oracle `nodeDig`. -/
def treeSiblingsOf (nodeDig : Nat → Nat → D) : Nat → List Nat → List D
  | 0, _ => []
  | g + 1, frontier =>
    Pruned.missingSiblings (nodeDig (g + 1)) frontier ++
      treeSiblingsOf nodeDig g (Pruned.parentIndices frontier)

/-- Canonical `PrunedPaths D` extracted from a finalized `SingleRootDag`. -/
def prunedProof (dag : SingleRootDag H top root) (indices : Array Nat) : PrunedPaths D where
  siblingHashes :=
    (treeSiblingsOf dag.nodeDig top (indices.toList.toFinset.sort (· ≤ ·))).toArray

/-- Frontier-node agreement invariant for `Pruned.walk` against `dag` and `openedRows`. -/
private structure GoodDag (dag : SingleRootDag H top root) (dims : Array Dimensions)
    (indices : Array Nat) (openedRows : Array (Array (Array T)))
    (g : Nat) (n : Pruned.Node T D) : Prop where
  slot : ∃ s < dag.nNodes, dag.lvl s = top - g ∧ dag.idx s = n.index ∧ n.digest = dag.dig s
  rows : ∃ (q : Nat) (hq : q < indices.size),
    n.rows = (openedRows.getD q #[]).toList ∧
    (indices[q]'hq) >>> (top - g) = n.index
  below : ∀ e ∈ n.below,
    e.1 >>> (top - g) = n.index ∧ e.2 = ((dag.pathOf e.1).take (top - g)).reverse

private theorem addSibling_goodDag {dag : SingleRootDag H top root} {dims : Array Dimensions}
    {indices : Array Nat} {openedRows : Array (Array (Array T))}
    {g : Nat} (hg : g < top) {m : Pruned.Node T D}
    (hm : GoodDag dag dims indices openedRows (g + 1) m)
    {s : D} (hs : s = dag.nodeDig (g + 1) (m.index ^^^ 1)) :
    ∀ e ∈ Pruned.addSibling s m.below,
      e.1 >>> (top - g) = m.index / 2 ∧
      e.2 = ((dag.pathOf e.1).take (top - g)).reverse := by
  intro e he
  simp only [Pruned.addSibling, List.mem_map] at he
  obtain ⟨⟨i, p⟩, hmem, rfl⟩ := he
  obtain ⟨hi, hp⟩ := hm.below _ hmem
  dsimp only at hi hp ⊢
  refine ⟨by rw [shift_succ hg, hi], ?_⟩
  rw [dag.take_pathOf hg, hi, List.reverse_append, hp, hs]
  rfl

private theorem goodDag_parent {dag : SingleRootDag H top root} {dims : Array Dimensions}
    {indices : Array Nat} {openedRows : Array (Array (Array T))}
    {leafOfQuery : Nat → Nat}
    (hQueryLeaf : ∀ q (hq : q < indices.size),
      leafOfQuery q < dag.nUnique ∧ dag.idx (leafOfQuery q) = indices[q]'hq)
    (hInj : ∀ q, q < indices.size → ∀ L, 0 < L → L ≤ top →
      let s := dag.anc (leafOfQuery q) L
      dag.dig s = Merkle.inject H dims.toList (openedRows.getD q #[]).toList (top - L) (dag.preDig s))
    {g : Nat} (hg : g < top) {n : Pruned.Node T D}
    (hn : GoodDag dag dims indices openedRows (g + 1) n)
    {s : D} (hs : s = dag.nodeDig (g + 1) (n.index ^^^ 1))
    {bs : List (Nat × List D)}
    (hbs : ∀ e ∈ bs, e.1 >>> (top - g) = n.index / 2 ∧
      e.2 = ((dag.pathOf e.1).take (top - g)).reverse) :
    GoodDag dag dims indices openedRows g (n.parent H dims.toList g s bs) := by
  obtain ⟨sn, hsnLt, hsnLvl, hsnIdx, hsnDig⟩ := hn.slot
  obtain ⟨q, hq, hqRows, hqIdx⟩ := hn.rows
  have hsnLtTop : dag.lvl sn < top := by omega
  have hsnNe : sn ≠ dag.rootSlot := fun h => by subst h; rw [dag.root_lvl] at hsnLtTop; omega
  have husn := dag.used_of_ne_root hsnLt hsnNe
  obtain ⟨_, hpLt, _, hpLvl, hpIdx⟩ := dag.parent_spec_of_used hsnLt husn
  have hLpos : 0 < top - g := by omega
  have hLle : top - g ≤ top := Nat.sub_le _ _
  have huqLt : leafOfQuery q < dag.nNodes :=
    Nat.lt_of_lt_of_le (hQueryLeaf q hq).1 dag.step.nUnique_le
  have huqLvl : dag.lvl (leafOfQuery q) = 0 := (dag.step.leaf_spec _ (hQueryLeaf q hq).1).1
  obtain ⟨haLt, haLvl, haIdx⟩ := dag.anc_spec huqLt (top - g) (by omega)
  have hancEq : dag.anc (leafOfQuery q) (top - g) = dag.parentSlot sn :=
    dag.slot_unique haLt hpLt (by omega)
      (by rw [haIdx, (hQueryLeaf q hq).2, shift_succ hg, hqIdx, hpIdx, hsnIdx])
  have hdigEq : dag.dig (dag.parentSlot sn) =
      Merkle.inject H dims.toList n.rows g (dag.preDig (dag.parentSlot sn)) := by
    have hi := hInj q hq (top - g) hLpos hLle
    dsimp only at hi
    rw [hancEq, ← hqRows, show top - (top - g) = g by omega] at hi
    exact hi
  refine
    { slot := ⟨dag.parentSlot sn, hpLt, by omega, by rw [hpIdx, hsnIdx]; rfl, ?_⟩
      rows := ⟨q, hq, hqRows, by show _ = n.index / 2; rw [shift_succ hg, hqIdx]⟩
      below := fun e he => by
        rcases List.mem_append.mp he with he | he
        · exact addSibling_goodDag hg hn hs e he
        · exact hbs e he }
  show Merkle.inject H dims.toList n.rows g (Merkle.parent H n.index n.digest s) =
    dag.dig (dag.parentSlot sn)
  rw [hdigEq, hsnDig, hs, ← hsnIdx, dag.nodeDig_sib_of_slot hsnLt hg hsnLvl,
      dag.parent_sibDigest hsnLt husn]

private theorem ascend_dag {dag : SingleRootDag H top root} {dims : Array Dimensions}
    {indices : Array Nat} {openedRows : Array (Array (Array T))}
    {leafOfQuery : Nat → Nat}
    (hQueryLeaf : ∀ q (hq : q < indices.size),
      leafOfQuery q < dag.nUnique ∧ dag.idx (leafOfQuery q) = indices[q]'hq)
    (hInj : ∀ q, q < indices.size → ∀ L, 0 < L → L ≤ top →
      let s := dag.anc (leafOfQuery q) L
      dag.dig s = Merkle.inject H dims.toList (openedRows.getD q #[]).toList (top - L) (dag.preDig s))
    {g : Nat} (hg : g < top) :
    ∀ (nodes : List (Pruned.Node T D)),
      (∀ n ∈ nodes, GoodDag dag dims indices openedRows (g + 1) n) →
      (nodes.map (·.index)).Pairwise (· < ·) →
      ∀ rest : List D,
      ∃ parents,
        Pruned.ascend H dims.toList g nodes
          (Pruned.missingSiblings (dag.nodeDig (g + 1)) (nodes.map (·.index)) ++ rest) =
          some (parents, rest) ∧
        (∀ p ∈ parents, GoodDag dag dims indices openedRows g p) ∧
        parents.map (·.index) = Pruned.parentIndices (nodes.map (·.index)) ∧
        keys parents = keys nodes
  | [], _, _, rest =>
    ⟨[], by simp [Pruned.ascend, Pruned.missingSiblings], by simp,
     by simp [Pruned.parentIndices], rfl⟩
  | [n], hgood, _, rest => by
    have hn := hgood n List.mem_cons_self
    refine ⟨[n.parent H dims.toList g (dag.nodeDig (g + 1) (n.index ^^^ 1)) []], ?_, ?_, ?_, ?_⟩
    · simp [Pruned.ascend, Pruned.missingSiblings]
    · intro p hp
      rw [List.mem_singleton] at hp; subst hp
      exact goodDag_parent hQueryLeaf hInj hg hn rfl (by simp)
    · simp [Pruned.parentIndices, Pruned.Node.parent]
    · simp [keys, Pruned.Node.parent, keys_addSibling]
  | n :: m :: ns, hgood, hsorted, rest => by
    have hn := hgood n List.mem_cons_self
    have hm := hgood m (List.mem_cons_of_mem _ List.mem_cons_self)
    have hns : ∀ p ∈ ns, GoodDag dag dims indices openedRows (g + 1) p :=
      fun p hp => hgood p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hsorted
    obtain ⟨⟨hnm, _⟩, hmns, hsns⟩ := hsorted
    by_cases hpair : n.index / 2 = m.index / 2
    · obtain ⟨parents, hasc, hpgood, hidx, hkeys⟩ :=
        ascend_dag hQueryLeaf hInj hg ns hns hsns rest
      have hmx : m.index = n.index ^^^ 1 := xor_one_of_pair hnm hpair
      have hnx : n.index = m.index ^^^ 1 := xor_one_of_pair' hnm hpair
      obtain ⟨sn, hsnLt, hsnLvl, hsnIdx, hsnDig⟩ := hn.slot
      obtain ⟨sm, hsmLt, hsmLvl, hsmIdx, hsmDig⟩ := hm.slot
      have hmDig : m.digest = dag.nodeDig (g + 1) (n.index ^^^ 1) := by
        rw [← hmx, ← hsmIdx, hsmDig, dag.nodeDig_of_slot hsmLt hsmLvl]
      have hnDig : n.digest = dag.nodeDig (g + 1) (m.index ^^^ 1) := by
        rw [← hnx, ← hsnIdx, hsnDig, dag.nodeDig_of_slot hsnLt hsnLvl]
      refine ⟨n.parent H dims.toList g m.digest (Pruned.addSibling n.digest m.below) :: parents,
        ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.map_cons, Pruned.missingSiblings,
            ite_eq_left_of_eq_true _ _ (eq_true hpair), Pruned.ascend.eq_def]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpair), hasc]
        rfl
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · refine goodDag_parent hQueryLeaf hInj hg hn hmDig fun e he => ?_
          rw [hpair]
          exact addSibling_goodDag hg hm hnDig e he
        · exact hpgood p hp
      · rw [List.map_cons, List.map_cons, List.map_cons, Pruned.parentIndices,
            ite_eq_left_of_eq_true _ _ (eq_true hpair), hidx]
        rfl
      · simp only [keys, List.flatMap_cons, Pruned.Node.parent, List.map_append,
            keys_addSibling, List.append_assoc] at hkeys ⊢
        rw [hkeys]
    · obtain ⟨parents, hasc, hpgood, hidx, hkeys⟩ :=
        ascend_dag hQueryLeaf hInj hg (m :: ns)
          (fun p hp => hgood p (List.mem_cons_of_mem _ hp))
          (by simpa only [List.map_cons, List.pairwise_cons] using And.intro hmns hsns) rest
      refine ⟨n.parent H dims.toList g (dag.nodeDig (g + 1) (n.index ^^^ 1)) [] :: parents,
        ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons] at hasc
        rw [List.map_cons, List.map_cons, Pruned.missingSiblings,
            ite_eq_right_of_eq_false _ _ (eq_false hpair), List.cons_append, Pruned.ascend.eq_def]
        dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false hpair), hasc]
        rfl
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact goodDag_parent hQueryLeaf hInj hg hn rfl (by simp)
        · exact hpgood p hp
      · simp only [List.map_cons] at hidx
        rw [List.map_cons, List.map_cons, List.map_cons, Pruned.parentIndices,
            ite_eq_right_of_eq_false _ _ (eq_false hpair), hidx]
        rfl
      · simp only [keys, List.flatMap_cons, Pruned.Node.parent,
            keys_addSibling, List.append_nil] at hkeys ⊢
        rw [hkeys]

private theorem walk_dag {dag : SingleRootDag H top root} {dims : Array Dimensions}
    {indices : Array Nat} {openedRows : Array (Array (Array T))}
    {leafOfQuery : Nat → Nat}
    (hQueryLeaf : ∀ q (hq : q < indices.size),
      leafOfQuery q < dag.nUnique ∧ dag.idx (leafOfQuery q) = indices[q]'hq)
    (hInj : ∀ q, q < indices.size → ∀ L, 0 < L → L ≤ top →
      let s := dag.anc (leafOfQuery q) L
      dag.dig s = Merkle.inject H dims.toList (openedRows.getD q #[]).toList (top - L) (dag.preDig s)) :
    ∀ g, g ≤ top →
      ∀ nodes : List (Pruned.Node T D),
        (∀ n ∈ nodes, GoodDag dag dims indices openedRows g n) →
        (nodes.map (·.index)).Pairwise (· < ·) →
        ∀ rest : List D,
        ∃ final,
          Pruned.walk H dims.toList g nodes
            (treeSiblingsOf dag.nodeDig g (nodes.map (·.index)) ++ rest) = some (final, rest) ∧
          (∀ n ∈ final, GoodDag dag dims indices openedRows 0 n) ∧
          keys final = keys nodes
  | 0, _, nodes, hgood, _, rest =>
    ⟨nodes, by simp [Pruned.walk, treeSiblingsOf], hgood, rfl⟩
  | g + 1, hg, nodes, hgood, hsorted, rest => by
    obtain ⟨parents, hasc, hpgood, hidx, hkeys⟩ :=
      ascend_dag hQueryLeaf hInj (g := g) (by omega) nodes hgood hsorted
        (treeSiblingsOf dag.nodeDig g (Pruned.parentIndices (nodes.map (·.index))) ++ rest)
    have hpsorted : (parents.map (·.index)).Pairwise (· < ·) :=
      hidx ▸ (parentIndices_spec _ hsorted).1
    obtain ⟨final, hwalk, hfgood, hfkeys⟩ :=
      walk_dag hQueryLeaf hInj g (by omega) parents hpgood hpsorted rest
    refine ⟨final, ?_, hfgood, hfkeys.trans hkeys⟩
    rw [treeSiblingsOf, List.append_assoc, Pruned.walk, hasc, ← hidx]
    exact hwalk

private theorem mem_zip_indices {indices : Array Nat} {openedRows : Array (Array (Array T))}
    (hsz : openedRows.size = indices.size) {pair : Nat × List (Array T)}
    (hmem : pair ∈ indices.toList.zip (openedRows.toList.map (·.toList))) :
    ∃ (q : Nat) (hq : q < indices.size),
      pair.1 = indices[q]'hq ∧ pair.2 = (openedRows.getD q #[]).toList := by
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨q, hq, hEq⟩ := hmem
  rw [List.length_zip, List.length_map, Array.length_toList, Array.length_toList, hsz,
      Nat.min_self] at hq
  rw [List.getElem_zip, List.getElem_map] at hEq
  refine ⟨q, hq, ?_, ?_⟩
  · have h1 := congrArg Prod.fst hEq
    simpa using h1.symm
  · have h2 := congrArg Prod.snd hEq
    have hget : openedRows.getD q #[] = openedRows[q]'(by omega) := by
      simp [Array.getD, show q < openedRows.size by omega]
    rw [hget]
    simpa using h2.symm

private theorem mem_zip_of_idx {indices : Array Nat} {openedRows : Array (Array (Array T))}
    (hsz : openedRows.size = indices.size) {a : Nat} (ha : a ∈ indices.toList) :
    ∃ rs, (a, rs) ∈ indices.toList.zip (openedRows.toList.map (·.toList)) := by
  rw [List.mem_iff_getElem] at ha
  obtain ⟨q, hq, rfl⟩ := ha
  have hq' : q < (indices.toList.zip (openedRows.toList.map (·.toList))).length := by
    rw [List.length_zip, List.length_map, Array.length_toList, Array.length_toList, hsz, Nat.min_self]
    exact hq
  refine ⟨(openedRows.toList.map (·.toList))[q]'(by simp [hsz]; exact hq), ?_⟩
  have hmem := List.getElem_mem hq'
  simpa [List.getElem_zip] using hmem

private theorem climb_dag (dag : SingleRootDag H top root) {dims : Array Dimensions}
    {rows : List (Array T)} {u : Nat}
    (hu : u < dag.nUnique)
    (hInj : ∀ L, 0 < L → L ≤ top →
      let s := dag.anc u L
      dag.dig s = Merkle.inject H dims.toList rows (top - L) (dag.preDig s)) :
    ∀ k, k ≤ top →
      Merkle.climb H dims.toList rows (top - k) (dag.idx u >>> k)
        (dag.dig (dag.anc u k)) ((dag.pathOf (dag.idx u)).drop k) = root := by
  suffices h : ∀ d k, k ≤ top → top - k = d →
      Merkle.climb H dims.toList rows (top - k) (dag.idx u >>> k)
        (dag.dig (dag.anc u k)) ((dag.pathOf (dag.idx u)).drop k) = root by
    intro k hk; exact h (top - k) k hk rfl
  intro d
  induction d with
  | zero =>
    intro k hk hd
    have hkt : k = top := by omega
    subst hkt
    have hdrop : (dag.pathOf (dag.idx u)).drop k = [] := by
      rw [List.drop_eq_nil_iff, dag.length_pathOf]
    rw [hdrop, Merkle.climb]
    have huLt : u < dag.nNodes := Nat.lt_of_lt_of_le hu dag.step.nUnique_le
    have huLvl : dag.lvl u = 0 := (dag.step.leaf_spec u hu).1
    rw [dag.anc_eq_root huLt (by omega), dag.root_dig]
  | succ d ih =>
    intro k hk hd
    have hkLt : k < top := by omega
    have hdrop : (dag.pathOf (dag.idx u)).drop k =
        dag.nodeDig (top - k) ((dag.idx u >>> k) ^^^ 1) ::
        (dag.pathOf (dag.idx u)).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [dag.length_pathOf]; exact hkLt),
          dag.getElem_pathOf _ _ hkLt]
    rw [hdrop, Merkle.climb]
    have huLt : u < dag.nNodes := Nat.lt_of_lt_of_le hu dag.step.nUnique_le
    have huLvl : dag.lvl u = 0 := (dag.step.leaf_spec u hu).1
    obtain ⟨haLt, haLvl, haIdx⟩ := dag.anc_spec huLt k (by omega)
    have hne : dag.anc u k ≠ dag.rootSlot := fun h => by rw [h, dag.root_lvl] at haLvl; omega
    have huA := dag.used_of_ne_root haLt hne
    have htopK : top - k = (top - (k + 1)) + 1 := by omega
    have hsib : dag.nodeDig (top - k) ((dag.idx u >>> k) ^^^ 1) = dag.sibDigest (dag.anc u k) := by
      rw [htopK, ← haIdx]
      exact dag.nodeDig_sib_of_slot haLt (by omega) (by omega)
    rw [hsib, ← haIdx, dag.parent_sibDigest haLt huA]
    have hpar : dag.parentSlot (dag.anc u k) = dag.anc u (k + 1) := rfl
    rw [hpar]
    have hsub1 : top - k - 1 = top - (k + 1) := by omega
    rw [hsub1, ← hInj (k + 1) (by omega) (by omega)]
    have hshr : (dag.idx (dag.anc u k)) / 2 = dag.idx u >>> (k + 1) := by
      rw [haIdx, Nat.shiftRight_succ]
    rw [hshr]
    exact ih (k + 1) (by omega) (by omega)

/-- **Master Single-Root DAG → `prunedMmcs` Acceptance Theorem.**
Reusable by both `v7InputMmcs` (multi-height batches with injections) and
`v7FriMmcs` (single-height FRI commit batches). -/
theorem toPrunedMmcs [DecidableEq D] (dag : SingleRootDag H top root)
    {dims : Array Dimensions} {indices : Array Nat} {openedRows : Array (Array (Array T))}
    {leafOfQuery : Nat → Nat}
    (hDimsNe : dims.size > 0)
    (hTop : Merkle.maxLogHeight dims.toList = top)
    (hRowsSize : openedRows.size = indices.size)
    (hWidths : ∀ q, q < indices.size →
      Merkle.widthsMatch dims.toList (openedRows.getD q #[]).toList = true)
    (hQueryLeaf : ∀ q (hq : q < indices.size),
      leafOfQuery q < dag.nUnique ∧ dag.idx (leafOfQuery q) = indices[q]'hq)
    (hLeafHash : ∀ q, q < indices.size →
      Merkle.groupDigest H dims.toList (openedRows.getD q #[]).toList top =
        dag.dig (leafOfQuery q))
    (hInj : ∀ q, q < indices.size → ∀ L, 0 < L → L ≤ top →
      let s := dag.anc (leafOfQuery q) L
      dag.dig s = Merkle.inject H dims.toList (openedRows.getD q #[]).toList (top - L) (dag.preDig s)) :
    let proof := dag.prunedProof indices
    let paths := indices.map dag.pathOf
    restorePaths H dims indices openedRows proof = some paths ∧
    Merkle.verifyOpenings H root dims indices openedRows paths = true ∧
    (prunedMmcs H).verifyMultiBatch root dims indices openedRows proof = true := by
  -- 1. Prove `restorePaths ... = some (indices.map dag.pathOf)`:
  have hRestore : restorePaths H dims indices openedRows (dag.prunedProof indices) =
      some (indices.map dag.pathOf) := by
    set queries := indices.toList.zip (openedRows.toList.map (·.toList))
    set leaves := Pruned.leaves H dims.toList top queries
    set S := queries.mergeSort fun a b => decide (a.1 ≤ b.1)
    set E := S.eraseRepsBy fun a b => a.1 == b.1
    have hsorted : S.Pairwise (fun a b => a.1 ≤ b.1) := by
      have := List.pairwise_mergeSort
        (le := fun a b : Nat × List (Array T) => decide (a.1 ≤ b.1))
        (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
        queries
      simpa only [decide_eq_true_eq] using this
    obtain ⟨hE1, hE2, hE3⟩ := eraseRepsBy_fst S hsorted
    have hmem : ∀ a, a ∈ E.map Prod.fst ↔ a ∈ indices.toList := by
      intro a
      constructor
      · intro ha
        obtain ⟨pair, hpE, rfl⟩ := List.mem_map.mp ha
        obtain ⟨q, hq, hq1, _⟩ := mem_zip_indices hRowsSize (List.mem_mergeSort.mp (hE2 pair hpE))
        rw [hq1]; exact List.mem_iff_getElem.mpr ⟨q, by simpa using hq, by simp⟩
      · intro ha
        obtain ⟨rs, hrs⟩ := mem_zip_of_idx hRowsSize ha
        obtain ⟨y, hy, hya⟩ := hE3 _ (List.mem_mergeSort.mpr hrs)
        exact List.mem_map.mpr ⟨y, hy, hya⟩
    have hLeavesGood : ∀ n ∈ leaves, GoodDag dag dims indices openedRows top n := by
      intro n hn
      obtain ⟨⟨i, rs⟩, hqE, rfl⟩ := List.mem_map.mp hn
      obtain ⟨q, hq, hqi, hqrs⟩ := mem_zip_indices hRowsSize (List.mem_mergeSort.mp (hE2 _ hqE))
      dsimp only at hqi hqrs ⊢
      have huqLt : leafOfQuery q < dag.nNodes :=
        Nat.lt_of_lt_of_le (hQueryLeaf q hq).1 dag.step.nUnique_le
      refine
        { slot := ⟨leafOfQuery q, huqLt,
            by rw [(dag.step.leaf_spec _ (hQueryLeaf q hq).1).1, Nat.sub_self],
            by rw [(hQueryLeaf q hq).2, ← hqi],
            by rw [hqrs, hLeafHash q hq]⟩
          rows := ⟨q, hq, hqrs, by rw [Nat.sub_self, Nat.shiftRight_zero, hqi]⟩
          below := fun e he => by
            rw [List.mem_singleton] at he; subst he
            simp }
    have hLeavesIdx : leaves.map (·.index) = indices.toList.toFinset.sort (· ≤ ·) := by
      have hMapEq : leaves.map (·.index) = E.map Prod.fst := by
        simp only [leaves, Pruned.leaves, E, S, List.map_map]; rfl
      rw [hMapEq]
      exact List.Pairwise.eq_of_mem_iff hE1 (Finset.sortedLT_sort _).pairwise fun a => by
        rw [hmem, Finset.mem_sort, List.mem_toFinset]
    have hLeavesKeys : ∀ i ∈ indices, i ∈ keys leaves := by
      intro i hi
      obtain ⟨y, hy, hyi⟩ := List.mem_map.mp ((hmem i).mpr (Array.mem_toList_iff.mpr hi))
      simp only [keys, leaves, Pruned.leaves, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨y, hy, rfl⟩, (y.1, []), List.mem_singleton_self _, hyi⟩
    have hLeavesSorted : (leaves.map (·.index)).Pairwise (· < ·) := by
      rw [hLeavesIdx]; exact (Finset.sortedLT_sort _).pairwise
    obtain ⟨final, hwalk, hfgood, hfkeys⟩ :=
      walk_dag hQueryLeaf hInj top (Nat.le_refl _) leaves hLeavesGood hLeavesSorted []
    rw [hLeavesIdx, List.append_nil] at hwalk
    have hDimsEmpty : dims.isEmpty = false := by
      simp [Array.isEmpty, Nat.ne_of_gt hDimsNe]
    unfold restorePaths
    simp only [hDimsEmpty, hRowsSize, bne_self_eq_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, hTop, prunedProof, List.toList_toArray]
    rw [hwalk]
    simp only
    rw [Array.mapM_eq_mapM_toList, mapM_some _ dag.pathOf]
    · apply congrArg some
      apply Array.ext'
      simp
    · intro i hi
      have hkey : i ∈ keys final := hfkeys ▸ hLeavesKeys i (Array.mem_toList_iff.mp hi)
      simp only [keys, List.mem_flatMap, List.mem_map] at hkey
      obtain ⟨n, hn, ⟨_, p⟩, hp, rfl⟩ := hkey
      obtain ⟨q, hlookup, hq⟩ := lookup_of_mem (final.flatMap (·.below)) _
        ⟨p, List.mem_flatMap.mpr ⟨n, hn, hp⟩⟩
      obtain ⟨n', hn', hq'⟩ := List.mem_flatMap.mp hq
      have hpath := ((hfgood n' hn').below _ hq').2
      dsimp only at hpath
      rw [hlookup, Option.map_some, hpath, Nat.sub_zero, List.reverse_reverse,
          List.take_of_length_le (by rw [dag.length_pathOf])]
  -- 2. Prove `Merkle.verifyOpenings ... = true`:
  have hVerify : Merkle.verifyOpenings H root dims indices openedRows (indices.map dag.pathOf) = true := by
    simp only [Merkle.verifyOpenings, hRowsSize, Array.size_map, beq_self_eq_true, Bool.true_and,
      List.all_eq_true, List.mem_range]
    intro q hq
    have hgetI : indices[q]? = some (indices[q]'hq) := Array.getElem?_eq_getElem hq
    have hgetR : openedRows[q]? = some (openedRows.getD q #[]) := by
      rw [Array.getElem?_eq_getElem (by omega)]
      simp [Array.getD, show q < openedRows.size by omega]
    have hgetP : (indices.map dag.pathOf)[q]? = some (dag.pathOf (indices[q]'hq)) := by
      rw [Array.getElem?_eq_getElem (by simp; exact hq), Array.getElem_map]
    rw [hgetI, hgetR, hgetP]
    simp only [Merkle.verifyOpening, hTop, Bool.and_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq, decide_eq_true_eq]
    have huq := (hQueryLeaf q hq).1
    have hidxEq := (hQueryLeaf q hq).2
    refine ⟨⟨⟨⟨Nat.ne_of_gt hDimsNe, hWidths q hq⟩, dag.length_pathOf _⟩, ?_⟩, ?_⟩
    · rw [← hidxEq]; exact (dag.step.leaf_spec _ huq).2
    · rw [hLeafHash q hq, ← hidxEq]
      have hclimb := dag.climb_dag huq (hInj q hq) 0 (Nat.zero_le _)
      simpa [anc] using hclimb
  -- 3. Combine into `prunedMmcs`:
  refine ⟨hRestore, hVerify, ?_⟩
  show (match restorePaths H dims indices openedRows (dag.prunedProof indices) with
    | some paths => Merkle.verifyOpenings H root dims indices openedRows paths
    | none => false) = true
  rw [hRestore]
  exact hVerify

/-! ## 4. Input-MMCS Row Builder from Per-Slot Matrix Rows -/

private theorem widthsMatch_of_getElem {dims : List Dimensions} {rows : List (Array T)}
    (hlen : rows.length = dims.length)
    (hw : ∀ m (hm : m < dims.length), (rows[m]'(by omega)).size = (dims[m]'hm).width) :
    Merkle.widthsMatch dims rows = true := by
  induction dims generalizing rows with
  | nil =>
    cases rows with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases rows with
    | nil => simp at hlen
    | cons r rs =>
      simp only [Merkle.widthsMatch, Bool.and_eq_true, beq_iff_eq]
      exact ⟨hw 0 (Nat.zero_lt_succ _),
        ih (by simpa using hlen) (fun m hm => hw (m + 1) (Nat.succ_lt_succ hm))⟩

/-- Concatenation of `slotRow m` across all matrices `m < dims.size` of log-height `h`. -/
def groupRowsAt (dims : List Dimensions) (slotRow : Nat → Array T) (h : Nat) : List T :=
  (dims.zipIdx.filter fun (d, _) => d.logHeight == h).flatMap fun (_, m) => (slotRow m).toList

private theorem groupRows_eq_groupRowsAt {dims : List Dimensions} {rows : List (Array T)}
    {slotRow : Nat → Array T} {h : Nat}
    (hlen : rows.length = dims.length)
    (hmatch : ∀ m (hm : m < dims.length), (dims[m]'hm).logHeight = h →
      rows[m]'(by omega) = slotRow m) :
    Merkle.groupRows dims rows h = groupRowsAt dims slotRow h := by
  suffices gen : ∀ (off : Nat) (ds : List Dimensions) (rs : List (Array T))
      (hl : rs.length = ds.length),
      (∀ m (hm : m < ds.length), (ds[m]'hm).logHeight = h →
        rs[m]'(by rw [hl]; exact hm) = slotRow (off + m)) →
      Merkle.groupRows ds rs h =
        ((ds.zipIdx off).filter fun (d, _) => d.logHeight == h).flatMap
          fun (_, m) => (slotRow m).toList by
    simpa [groupRowsAt] using gen 0 dims rows hlen (fun m hm he => by simpa using hmatch m hm he)
  intro off ds
  induction ds generalizing off with
  | nil =>
    intro rs hlen' _
    cases rs with
    | nil => rfl
    | cons _ _ => simp at hlen'
  | cons d ds ih =>
    intro rs hlen' hm'
    cases rs with
    | nil => simp at hlen'
    | cons r rs =>
      simp only [Merkle.groupRows, List.zipIdx_cons, List.filter_cons, beq_iff_eq]
      by_cases hdh : d.logHeight = h
      · simp only [hdh, ↓reduceIte, List.flatMap_cons]
        have hr0 : r = slotRow off := by simpa using hm' 0 (Nat.zero_lt_succ _) hdh
        rw [hr0, ih (off + 1) rs (by simpa using hlen') (fun m hm he => by
          have := hm' (m + 1) (Nat.succ_lt_succ hm) he
          simpa [Nat.add_assoc, Nat.add_comm 1 m] using this)]
      · simp only [hdh, ↓reduceIte]
        exact ih (off + 1) rs (by simpa using hlen') (fun m hm he => by
          have := hm' (m + 1) (Nat.succ_lt_succ hm) he
          simpa [Nat.add_assoc, Nat.add_comm 1 m] using this)

/-- Build `openedRows` for a multi-height input batch from per-slot matrix rows
`slotMatRow s m` and directly discharge `SingleRootDag.toPrunedMmcs`! -/
theorem buildOpenedRows_toPrunedMmcs [DecidableEq D] (dag : SingleRootDag H top root)
    {dims : Array Dimensions} {indices : Array Nat}
    {leafOfQuery : Nat → Nat} (slotMatRow : Nat → Nat → Array T)
    (hDimsNe : dims.size > 0)
    (hTop : Merkle.maxLogHeight dims.toList = top)
    (hQueryLeaf : ∀ q (hq : q < indices.size),
      leafOfQuery q < dag.nUnique ∧ dag.idx (leafOfQuery q) = indices[q]'hq)
    (hSlotWidths : ∀ s < dag.nNodes, ∀ m (hm : m < dims.size),
      (dims[m]'hm).logHeight = top - dag.lvl s → (slotMatRow s m).size = (dims[m]'hm).width)
    (hLeafDig : ∀ u < dag.nUnique,
      dag.dig u = H.hashRows (groupRowsAt dims.toList (slotMatRow u) top).toArray)
    (hMergeDig : ∀ s, dag.nUnique ≤ s → s < dag.nNodes →
      let h := top - dag.lvl s
      dag.dig s =
        if Merkle.hasHeight dims.toList h then
          H.compress (dag.preDig s) (H.hashRows (groupRowsAt dims.toList (slotMatRow s) h).toArray)
        else dag.preDig s) :
    let openedRows : Array (Array (Array T)) :=
      Array.ofFn (n := indices.size) fun q =>
        Array.ofFn (n := dims.size) fun m =>
          slotMatRow (dag.anc (leafOfQuery q.val) (top - (dims[m.val]'m.isLt).logHeight)) m.val
    let proof := dag.prunedProof indices
    let paths := indices.map dag.pathOf
    openedRows.size = indices.size ∧
    (∀ q (hq : q < indices.size), (openedRows[q]'(by simp [openedRows]; exact hq)).size = dims.size) ∧
    (∀ q (hq : q < indices.size), ∀ m (hm : m < dims.size),
      ((openedRows[q]'(by simp [openedRows]; exact hq))[m]'(by simp [openedRows]; exact hm)) =
        slotMatRow (dag.anc (leafOfQuery q) (top - (dims[m]'hm).logHeight)) m) ∧
    restorePaths H dims indices openedRows proof = some paths ∧
    Merkle.verifyOpenings H root dims indices openedRows paths = true ∧
    (prunedMmcs H).verifyMultiBatch root dims indices openedRows proof = true := by
  let openedRows : Array (Array (Array T)) :=
    Array.ofFn (n := indices.size) fun q =>
      Array.ofFn (n := dims.size) fun m =>
        slotMatRow (dag.anc (leafOfQuery q.val) (top - (dims[m.val]'m.isLt).logHeight)) m.val
  have hRowQ : ∀ q (hq : q < indices.size),
      openedRows.getD q #[] =
        Array.ofFn (n := dims.size) fun m =>
          slotMatRow (dag.anc (leafOfQuery q) (top - (dims[m.val]'m.isLt).logHeight)) m.val := by
    intro q hq
    simp [openedRows, Array.getD, hq]
  have hDimLe : ∀ m (hm : m < dims.size), (dims[m]'hm).logHeight ≤ top := fun m hm => by
    rw [← hTop]
    exact Merkle.le_maxLogHeight (Array.mem_toList_iff.mpr (Array.getElem_mem hm))
  have hGroupQ : ∀ q (hq : q < indices.size), ∀ L, L ≤ top →
      Merkle.groupRows dims.toList (openedRows.getD q #[]).toList (top - L) =
        groupRowsAt dims.toList (slotMatRow (dag.anc (leafOfQuery q) L)) (top - L) := by
    intro q hq L hL
    rw [hRowQ q hq]
    refine groupRows_eq_groupRowsAt (by simp) fun m hm hEq => ?_
    have hm' : m < dims.size := by simpa using hm
    have hdm : (dims[m]'hm').logHeight = top - L := by simpa using hEq
    have hsub : top - (dims[m]'hm').logHeight = L := by
      have := hDimLe m hm'; omega
    simp [hsub]
  have hAcc := dag.toPrunedMmcs (dims := dims) (indices := indices) (openedRows := openedRows)
    (leafOfQuery := leafOfQuery) hDimsNe hTop (by simp [openedRows])
    (fun q hq => by
      rw [hRowQ q hq]
      refine widthsMatch_of_getElem (by simp) fun m hm => ?_
      have hm' : m < dims.size := by simpa using hm
      have huq := (hQueryLeaf q hq).1
      have huLt : leafOfQuery q < dag.nNodes := Nat.lt_of_lt_of_le huq dag.step.nUnique_le
      have huLvl : dag.lvl (leafOfQuery q) = 0 := (dag.step.leaf_spec _ huq).1
      have hdLe := hDimLe m hm'
      obtain ⟨haLt, haLvl, _⟩ := dag.anc_spec huLt (top - (dims[m]'hm').logHeight) (by omega)
      simpa using hSlotWidths _ haLt m hm' (by omega))
    hQueryLeaf
    (fun q hq => by
      have hG := hGroupQ q hq 0 (Nat.zero_le _)
      simp only [Nat.sub_zero, anc] at hG
      unfold Merkle.groupDigest
      rw [hG, ← hLeafDig (leafOfQuery q) (hQueryLeaf q hq).1])
    (fun q hq L hLpos hLle => by
      have huq := (hQueryLeaf q hq).1
      have huLt : leafOfQuery q < dag.nNodes := Nat.lt_of_lt_of_le huq dag.step.nUnique_le
      have huLvl : dag.lvl (leafOfQuery q) = 0 := (dag.step.leaf_spec _ huq).1
      obtain ⟨haLt, haLvl, _⟩ := dag.anc_spec huLt L (by omega)
      have hge : dag.nUnique ≤ dag.anc (leafOfQuery q) L := by
        by_contra hlt
        have hl0 := (dag.step.leaf_spec _ (Nat.lt_of_not_ge hlt)).1
        omega
      have hmd := hMergeDig (dag.anc (leafOfQuery q) L) hge haLt
      dsimp only at hmd ⊢
      rw [haLvl, huLvl, Nat.zero_add] at hmd
      rw [hmd, Merkle.inject, Merkle.groupDigest, hGroupQ q hq L hLle])
  refine ⟨by simp, fun q hq => by simp,
    fun q hq m hm => by simp, hAcc.1, hAcc.2.1, hAcc.2.2⟩

end SingleRootDag

end PrunedTreeBridge

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.dagStepInv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dagStepInv_init

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.dagStepInv_k0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dagStepInv_k0

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.SingleRootDag.slot_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleRootDag.slot_unique

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.SingleRootDag.toPrunedMmcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleRootDag.toPrunedMmcs

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.SingleRootDag.buildOpenedRows_toPrunedMmcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleRootDag.buildOpenedRows_toPrunedMmcs

end Cryptix.CertiWHIR.Exec.Hop3Rom
