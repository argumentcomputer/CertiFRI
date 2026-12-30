import CryptixProofs.CertiAkita.Transcript

/-!
# Backward extraction from individual verifier histories

The distinguished terminal subtree determines the table used in every
row of the parent branch. The alignment event checks repeated messages,
the reconstructed tables, digit representations, and the fold cap.
The proof below derives the equations and the claimed opening from the
executed checks. Agreement is accounted for separately from acceptance.
-/

namespace Cryptix.CertiAkita.Quantum.Transcript

open FoldExtract

variable {q : ℕ} [NeZero q] (p : Params q) (seed : Challenge p) (st : Statement q)
  (a : Slot p → Proof q) (k : Fin (p.count+1)) (i : Fin 9) (α : Scalar q)
  (v : Vertex p) (half third : Fin q)

theorem terminal_check (ok : ∀ s, accepts p seed st s (a s))
    (shared : ∀ u : Steps p v, terminal p v (a (k,i,α,⟨v,u⟩)) =
      terminal p v (head p a k i α v)) (u : Steps p v) :
    TerminalExtract.check (terminal p v (head p a k i α v))
      (termChain p v u) (replies p a k i α v u) = true := by
  have h := (ok (k,i,α,⟨v,u⟩)).2
  simp only [Params.verify, Bool.and_eq_true] at h
  have hi := congrArg TerminalExtract.Statement.images (shared u)
  have he := congrArg TerminalExtract.Statement.partials (shared u)
  have hw := congrArg TerminalExtract.Statement.v (shared u)
  simp only [terminal] at hi he hw
  simp only [TerminalExtract.check, terminal, replies]
  rw [← hi, ← he, ← hw]
  exact h.2

theorem claim (hhalf : half + half = 1) (ok : ∀ s, accepts p seed st s (a s))
    (shared : ∀ u : Steps p v, terminal p v (a (k,i,α,⟨v,u⟩)) =
      terminal p v (head p a k i α v))
    (same : ∀ l, leafTable p a k i α v half l.val = table p a k half l) :
    (head p a k i α v).wClaim = mle v.val (FoldRows.read p (table p a k half)) := by
  have he := TerminalExtract.extract_correct (terminal p v (head p a k i α v)) half hhalf
    (termChain p v) (replies p a k i α v)
    (chain_step (termParams p v) (fun _ => .one))
    (terminal_check p seed st a k i α v ok shared)
  have hm : mle (Point.split v.val).coords (leafTable p a k i α v half) =
      (head p a k i α v).wClaim := he.2.2.1
  rw [(point p v).1] at hm
  refine hm.symm.trans (mle_congr v.val ?_)
  intro j hj
  rw [FusedTree.vertex_length v.property] at hj
  simpa only [FoldRows.read, hj, ↓reduceDIte] using same ⟨j,hj⟩

theorem table_checked (hq : 2 < q) (hhalf : half + half = 1)
    (ok : ∀ s, accepts p seed st s (a s)) (h : aligned p st a k half) :
    FoldRows.Checked p st (chain p seed k) (table p a k half) := by
  let start : Slot p := (k,0,zeroScalar q,⟨first p,0⟩)
  have fit := (p.accepted_shape _ _ _ _ _ (ok start).2).1
  obtain ⟨can, small, family⟩ := h
  refine ⟨hq, fit.1, fit.2.1, can, small, ?_⟩
  intro j b hb
  let t : Scalar q := ⟨b,hb⟩
  obtain ⟨tree,ht⟩ := family j t
  apply FusedTree.row_of_verify p st.cm st.op st.r st.v (coeff p (chain p seed k)) b
    j.val (FoldRows.read p (table p a k half)) tree j.isLt
  · intro n hn
    simp [FoldRows.read, Nat.not_lt.mpr hn]
  · intro rs hrs
    let r : Vertex p := ⟨rs,hrs⟩
    let s : Slot p := (k,j,t,⟨r,0⟩)
    have hh := ht r
    exact ⟨tape p seed s, a s, rfl, rfl, rfl, rfl, rfl, (point p r).1,
      (ok s).1, hh.1, claim p seed st a k j t r half hhalf ok hh.2.1 hh.2.2, (ok s).2⟩

/-- This event reads only the observed prefixes, reconstructed tables
and public constraints. In the second alternative all differing paths
individually authenticate to the same public statement. -/
def obstruction : Prop :=
  (¬∀ j, aligned p st a j half) ∨
  (¬samePaths p a half ∧ ∀ j, PathOK p st (FoldRows.paths p (table p a j half)))

def extracted : Prop :=
  WeakOpening p st (FoldRows.paths p (table p a 0 half)) (result p seed a half) ∧
    Params.value (result p seed a half).table st.r = st.v

/-- From the individual proofs, without any supplied successor table. -/
theorem assemble (hq : 2 < q) (hhalf : half + half = 1) (hthird : third + third + third = 1)
    (ok : ∀ s, accepts p seed st s (a s)) :
    extracted p seed st a half ∨ obstruction p st a half := by
  by_cases valid : ∀ j, aligned p st a j half
  · have rows := fun j => table_checked p seed st a j half hq hhalf ok (valid j)
    by_cases same : samePaths p a half
    · have h := FoldRows.extract_rows p st (FoldRows.paths p (table p a 0 half))
        half third hhalf hthird (chain p seed) (fun j => table p a j half)
        (chain_step p seed) same rows
      exact .inl ⟨h, weak_value p st _ _ h⟩
    · refine .inr (.inr ⟨same, ?_⟩)
      exact fun j => (FoldRows.branch p st _ _ half third hhalf hthird (rows j)).1
  · exact .inr (.inl valid)

end Cryptix.CertiAkita.Quantum.Transcript
