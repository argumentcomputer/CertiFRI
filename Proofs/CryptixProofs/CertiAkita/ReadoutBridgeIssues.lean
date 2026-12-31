import CryptixProofs.CertiAkita.ReadoutBridge
import CryptixProofs.CertiAkita.HonestBound

/-!
# Disjoint losses on the recorded one-fold byte transcript

A fused message at round j must agree across all leaves with the same
first j challenges. The converse reconstructs the tree from pairwise
consistency. The six events below refer to the same measured history.
A fixed priority ensures that even if several failures occur together
the reduction charges their joint mass only once.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.Transcript

open FoldExtract Sumcheck
open scoped Classical

variable {q : ℕ}

private theorem pathLength (tree : FusedTree.Tree q) (rs : List (Fin q)) :
    (FusedTree.path tree rs).length = rs.length := by
  induction rs generalizing tree with
  | nil => rfl
  | cons x xs ih => simp [FusedTree.path, ih]

private theorem pathEntry (tree : FusedTree.Tree q) (rs : List (Fin q)) (j : ℕ)
    (h : j < rs.length) :
    (FusedTree.path tree rs)[j]? = some (tree (rs.take j)) := by
  induction rs generalizing j tree with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [FusedTree.path, List.getElem?_cons_succ, List.take_succ_cons]
      exact ih _ _ (Nat.lt_of_succ_lt_succ h)

variable [NeZero q] (p : Params q)

/-- An explicit pair of different messages at a common prefix. -/
def PrefixConflict (f : Vertex p → List (FusedMsg q)) : Prop :=
  ∃ v w : Vertex p, ∃ j : Fin (p.tail+2),
    v.val.take j.val = w.val.take j.val ∧ (f v)[j.val]? ≠ (f w)[j.val]?

private def node (f : Vertex p → List (FusedMsg q)) : FusedTree.Tree q :=
  fun pre =>
    if h : ∃ v : Vertex p, v.val.take pre.length = pre then
      (f h.choose)[pre.length]?.getD ⟨0,0,0⟩
    else ⟨0,0,0⟩

private theorem node_spec (f : Vertex p → List (FusedMsg q))
    (len : ∀ v, (f v).length = p.tail+2) (ok : ¬PrefixConflict p f)
    (v : Vertex p) (j : ℕ) (hj : j < p.tail+2) :
    some (node p f (v.val.take j)) = (f v)[j]? := by
  have l : (v.val.take j).length = j := by
    rw [List.length_take, FusedTree.vertex_length v.property, Nat.min_eq_left hj.le]
  have h : ∃ w : Vertex p, w.val.take (v.val.take j).length = v.val.take j := ⟨v,by rw [l]⟩
  have hv := h.choose_spec
  rw [node,dite_eq_left h]
  generalize h.choose = w at hv ⊢
  rw [l] at hv
  have e : (f w)[j]? = (f v)[j]? :=
    Classical.byContradiction (fun bad => ok ⟨_,_,⟨j,hj⟩,hv,bad⟩)
  rw [l, e, List.getElem?_eq_getElem (by rw [len]; exact hj)]
  rfl

/-- On verifier-length messages, the absence of a compatible tree
is equivalent to a mismatch between two observed responses. -/
theorem tree_iff (f : Vertex p → List (FusedMsg q))
    (len : ∀ v, (f v).length = p.tail+2) :
    (∃ tree, ∀ v : Vertex p, f v = FusedTree.path tree v.val) ↔ ¬PrefixConflict p f := by
  constructor
  · rintro ⟨tree,h⟩ ⟨v,w,j,e,ne⟩
    apply ne
    rw [h v,h w,pathEntry tree v.val j.val (by rw [FusedTree.vertex_length v.property]; exact j.isLt),
      pathEntry tree w.val j.val (by rw [FusedTree.vertex_length w.property]; exact j.isLt), e]
  · intro ok
    refine ⟨node p f,fun v => ?_⟩
    apply List.ext_getElem
    · rw [len, pathLength, FusedTree.vertex_length v.property]
    · intro j hj dj
      have jlt := hj
      rw [len] at jlt
      have h := pathEntry (node p f) v.val j
        (by rw [FusedTree.vertex_length v.property]; exact jlt)
      rw [node_spec p f len ok v j jlt, List.getElem?_eq_getElem dj,
        List.getElem?_eq_getElem hj] at h
      exact (Option.some.inj h).symm

inductive Fault where
  | terminalPrefix
  | fusedPrefix
  | leaf
  | digits
  | cap
  | paths
  deriving DecidableEq, Repr

instance : Fintype Fault where
  elems := {.terminalPrefix, .fusedPrefix, .leaf, .digits, .cap, .paths}
  complete := by intro f; cases f <;> simp

variable (st : Statement q) (a : Slot p → Proof q) (half : Fin q)

/-- Only these three fields from the response can vary in the
terminal statement for a fixed vertex. -/
def terminalFields (π : Proof q) := (π.images, π.terminal.partials, π.wClaim)

theorem terminalFields_iff (v : Vertex p) (π ρ : Proof q) :
    terminalFields π = terminalFields ρ ↔ terminal p v π = terminal p v ρ := by
  simp only [terminalFields, terminal, Prod.mk.injEq, TerminalExtract.Statement.mk.injEq,
    true_and, and_true]

/-- The raw events need not be disjoint. The selector below assigns
one event to a failing history. Each witness uses recorded data. -/
def Defect : Fault → Prop
  | .terminalPrefix => ∃ k i b, ∃ (v : Vertex p) (u : Steps p v),
      terminalFields (a (k,i,b,⟨v,u⟩)) ≠ terminalFields (head p a k i b v)
  | .fusedPrefix => ∃ k i b, PrefixConflict p (fun v => (head p a k i b v).fused)
  | .leaf => ∃ k i b, ∃ (v : Vertex p) (l : Fin (2^(p.tail+2))), leafTable p a k i b v half l.val ≠ table p a k half l
  | .digits => ∃ k, ¬FoldRows.Canonical p (table p a k half)
  | .cap => ∃ k l, ¬Small st.cap (FoldRows.response p (table p a k half) l)
  | .paths => (∃ k, FoldRows.paths p (table p a k half) ≠ FoldRows.paths p (table p a 0 half)) ∧
      ∀ j, PathOK p st (FoldRows.paths p (table p a j half))

/-- Recover the exact witness family from five local consistency
checks. The common-prefix implication uses actual verifier acceptance
to rule out malformed fused message lengths. -/
theorem alignment_iff (seed : Challenge p)
    (ok : ∀ s, accepts p seed st s (a s)) :
    (∀ k, aligned p st a k half) ↔
      ¬ Defect p st a half .terminalPrefix ∧ ¬ Defect p st a half .fusedPrefix ∧
      ¬ Defect p st a half .leaf ∧ ¬ Defect p st a half .digits ∧
      ¬ Defect p st a half .cap := by
  have len (k : Fin (p.count+1)) (i : Fin 9) (b : Scalar q) (r : Vertex p) :
      (head p a k i b r).fused.length = p.tail+2 :=
    (p.accepted_shape _ _ _ _ _ (ok (k,i,b,⟨r,0⟩)).2).2.2.1
  constructor
  · intro good
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro ⟨k,i,b,v,u,ne⟩
      obtain ⟨_,family⟩ := (good k).2.2 i b
      exact ne ((terminalFields_iff p v _ _).mpr ((family v).2.1 u))
    · rintro ⟨k,i,b,issue⟩
      obtain ⟨tree,family⟩ := (good k).2.2 i b
      exact ((tree_iff p _ (len k i b)).mp ⟨tree,fun v => (family v).1⟩) issue
    · rintro ⟨k,i,b,v,l,ne⟩
      obtain ⟨_,family⟩ := (good k).2.2 i b
      exact ne ((family v).2.2 l)
    · rintro ⟨k,bad⟩
      exact bad (good k).1
    · rintro ⟨k,l,bad⟩
      exact bad ((good k).2.1 l)
  · rintro ⟨t,f,e,d,c⟩ k
    refine ⟨Classical.byContradiction (fun bad => d ⟨k,bad⟩),fun l => Classical.byContradiction (fun bad => c ⟨k,l,bad⟩),?_⟩
    intro i b
    obtain ⟨tree,h⟩ := (tree_iff p _ (len k i b)).mpr (fun bad => f ⟨k,i,b,bad⟩)
    refine ⟨tree,fun v => ⟨h v,fun u => ?_,fun l => ?_⟩⟩
    · exact (terminalFields_iff p v _ _).mp (Classical.byContradiction (fun bad => t ⟨k,i,b,v,u,bad⟩))
    · exact Classical.byContradiction (fun bad => e ⟨k,i,b,v,l,bad⟩)

/-- This priority is for accounting only. It imposes no changes on
the public verifier or the schedule. -/
def firstFault : Option Fault :=
  if Defect p st a half .terminalPrefix then some .terminalPrefix
  else if Defect p st a half .fusedPrefix then some .fusedPrefix
  else if Defect p st a half .leaf then some .leaf
  else if Defect p st a half .digits then some .digits
  else if Defect p st a half .cap then some .cap
  else if Defect p st a half .paths then some .paths
  else none

theorem firstFault_spec {f : Fault} (h : firstFault p st a half = some f) :
    Defect p st a half f := by
  unfold firstFault at h
  split_ifs at h <;> cases h <;> assumption

theorem firstFault_iff (seed : Challenge p) (ok : ∀ s, accepts p seed st s (a s)) :
    firstFault p st a half ≠ none ↔ obstruction p st a half := by
  have paths : Defect p st a half .paths ↔ ¬samePaths p a half ∧
      ∀ j, PathOK p st (FoldRows.paths p (table p a j half)) := by
    rw [Defect, samePaths, not_forall]
  rw [obstruction, alignment_iff p st a half seed ok, ← paths]
  unfold firstFault
  clear paths
  split_ifs <;> simp_all

abbrev Recorded := Fin (N p + 1) → Packet p

/-- Always decode the measured labels through the wire parser and
undo the actual schedule permutation before inspecting a history. -/
def observed (z : Recorded p) := histories p (schedule p) (parse p) z

def charged (f : Fault) (z : Recorded p) : Prop :=
  firstFault p st (observed p z) half = some f

theorem charged_unique {z : Recorded p} {f g : Fault}
    (hf : charged p st half f z) (hg : charged p st half g z) : f = g :=
  Option.some.inj (hf.symm.trans hg)

theorem charged_defect {z : Recorded p} {f : Fault}
    (h : charged p st half f z) : Defect p st (observed p z) half f :=
  firstFault_spec p st _ half h

variable (seed : Challenge p) {S : Type} [Fintype S]
  (U : Strategy S (Coins q) (Packet p)) (x : State S)

theorem history_accepts (z : Recorded p)
    (h : U.path (wireTest p st) (probes p seed) z x ≠ 0) :
    ∀ s, accepts p seed st s (observed p z s) := by
  intro s
  have valid := U.path_valid (wireTest p st) (probes p seed) z x h ((schedule p).symm s)
  rw [← check_eq_wire, probes, queries, Equiv.apply_symm_apply] at valid
  exact valid

/-- These subprobabilities are evaluated on the same initial state
and the same sequence of measurements as the extractor. -/
def loss (f : Fault) : ℝ :=
  U.event (wireTest p st) (probes p seed) x (charged p st half f)

theorem loss_nonneg (f : Fault) : 0 ≤ loss p st half seed U x f :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem incompatible_eq :
    incompatible p seed st U x half = ∑ f, loss p st half seed U x f := by
  unfold incompatible loss Strategy.event
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : U.path (wireTest p st) (probes p seed) z x = 0
  · simp [h]
  have iff := firstFault_iff p st (observed p z) half seed
    (history_accepts p st seed U x z h)
  change (if obstruction p st (observed p z) half then _ else _) = _
  rw [← iff]
  cases he : firstFault p st (observed p z) half with
  | none => simp [charged, he]
  | some f =>
    rw [Finset.sum_eq_single f]
    · simp [charged, he]
    · intro g _ hne
      simp [charged, he, Ne.symm hne]
    · simp

/-- Charge only branches where extraction actually failed. An
inconsistency need not destroy the output from the distinguished leaf. -/
def missed (f : Fault) : ℝ :=
  U.event (wireTest p st) (probes p seed) x (fun z =>
    charged p st half f z ∧ ¬ recovered p seed st (schedule p) (parse p) half z)

theorem missed_bounds (f : Fault) :
    0 ≤ missed p st half seed U x f ∧ missed p st half seed U x f ≤ loss p st half seed U x f := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  · unfold missed loss Strategy.event
    refine Finset.sum_le_sum fun z _ => ?_
    split
    · next h => exact (ite_eq_left h.1).symm.le
    · split <;> positivity

/-- Every all-accepted branch either opens the claimed table or has a
unique charged failure. This equality counts neither duplicated faults
nor faults on successful extractions. -/
theorem recorded_partition (third : Fin q) (hq : 2 < q)
    (hhalf : half + half = 1) (hthird : third + third + third = 1) :
    U.mass (wireTest p st) (probes p seed) x = opens p seed st U x half +
      ∑ f, missed p st half seed U x f := by
  unfold Strategy.mass opens missed Strategy.event
  rw [Finset.sum_comm (s := (Finset.univ : Finset Fault)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : U.path (wireTest p st) (probes p seed) z x = 0
  · simp [h]
  by_cases success : recovered p seed st (schedule p) (parse p) half z
  · simp [success]
  have ok := history_accepts p st seed U x z h
  have bad := (assemble p seed st (observed p z) half third hq hhalf hthird ok).resolve_left success
  have chargedSome := (firstFault_iff p st (observed p z) half seed ok).mpr bad
  obtain ⟨f,hf⟩ := Option.ne_none_iff_exists'.mp chargedSome
  rw [ite_eq_right success,zero_add,Finset.sum_eq_single f]
  · exact (ite_eq_left ⟨hf,success⟩).symm
  · intro g _ ne
    exact ite_eq_right (fun hg => ne (charged_unique p st half hg.1 hf))
  · simp

/-- Exact reduction on one state. Its signed readout difference is
multiplied by the number of possible distinguished calls. The remaining
terms are disjoint events on a single fully recorded history. -/
theorem extraction_identity (third : Fin q) (hq : 2 < q)
    (hhalf : half + half = 1) (hthird : third + third + third = 1) :
    let V := wireTest p st
    let cs := probes p seed
    ‖U.coherent V (List.ofFn cs) x‖ ^ 2 =
      opens p seed st U x half + (∑ f, missed p st half seed U x f) +
      N p * (U.oneReadout V cs x false - U.oneReadout V cs x true) := by
  dsimp only
  rw [← recorded_partition p st half seed U x third hq hhalf hthird, ← U.oneReadout_difference]
  ring

/-- One random position on the scheduled tape determines the acceptance
term. One random nonfinal position determines the response game. -/
theorem wire_extraction_breakdown (third : Fin q) (hx : ‖x‖ ^ 2 = 1) (hq : 2 < q)
    (hhalf : half + half = 1) (hthird : third + third + third = 1) :
    1 - 4 * (N p + 1 : ℝ) *
      (1 - (∑ i, ‖U.accept (wireTest p st) (probes p seed i) x‖ ^ 2) / (N p + 1 : ℝ)) -
      N p * wireAdvantage p seed st U x -
      (∑ f, missed p st half seed U x f) ≤ opens p seed st U x half := by
  rw [← Strategy.tapeBase_uniform_position, sub_le_iff_le_add, sub_le_iff_le_add]
  refine le_trans (U.tapeBase_le _ _ _ hx) ?_
  have h := extraction_identity p st half seed U x third hq hhalf hthird
  dsimp only at h
  rw [h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))

theorem honest_no_losses (f : ℕ → Fin q) (r : Point q) (cap : ℕ)
    (hhalf : half + half = 1) (hq : 2 < q)
    (hc : p.Covers) (hr : r.blocks.length = p.vars)
    (hcap : 2*p.count ≤ cap) (hterminal : q / 2 ≤ p.cap) :
    let s := statement p f r cap
    let D := Strategy.deterministic (send p f r)
    wireAdvantage p seed s D initial = 0 ∧
      ∀ e, loss p s half seed D initial e = 0 ∧ missed p s half seed D initial e = 0 := by
  let s := statement p f r cap
  let D := Strategy.deterministic (send p f r)
  refine ⟨wireAdvantage_common_basis p seed s D initial (fun _ _ => rfl),?_⟩
  have h := (honest_bound p f r cap seed half hhalf hq hc hr hcap hterminal).2.2
  rw [incompatible_eq] at h
  intro e
  have zero : loss p s half seed D initial e = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => loss_nonneg p s half seed D initial _)
      |>.mp h e (Finset.mem_univ e)
  have b := missed_bounds p s half seed D initial e
  exact ⟨zero,le_antisymm (b.2.trans_eq zero) b.1⟩

end Cryptix.CertiAkita.Quantum.Transcript
