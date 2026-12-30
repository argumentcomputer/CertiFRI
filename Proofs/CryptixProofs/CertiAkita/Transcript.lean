import CryptixProofs.CertiAkita.HonestTree
import Mathlib.Data.Fintype.Sigma

/-!
# Collecting a fold from individual interactive verifier runs

Each test receives one ordinary proof. Its verifier coins are fixed by
an index. An extractor with reversible access repeats these tests on
one state. It reconstructs the successor table from terminal answers
at the distinguished leaf. Consistency of the other histories is an
explicit loss in this experiment, never an input table from the prover.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.Transcript

open FoldExtract

variable {q : ℕ} [NeZero q] (p : Params q)

abbrev Vertex := {r : List (Fin q) // r ∈ FusedTree.vertices q (p.tail + 2)}
abbrev Scalar (q : ℕ) [NeZero q] := {a : Fin q // a ∈ FoldRows.points q}
abbrev Steps (v : Vertex p) := Fin (2^(Point.split v.val).blocks.length + 1)
abbrev Slot := Fin (p.count+1) × Fin 9 × Scalar q × (Σ v : Vertex p, Steps p v)

def first : Vertex p :=
  ⟨List.replicate (p.tail+2) 0, by
    suffices h : ∀ n, List.replicate n 0 ∈ FusedTree.vertices q n from h _
    intro n
    induction n with
    | zero => simp [FusedTree.vertices]
    | succ n ih =>
      rw [FusedTree.vertices, List.replicate_succ]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)⟩

def zeroScalar (q : ℕ) [NeZero q] : Scalar q := ⟨0, by simp [FoldRows.points]⟩

theorem point (v : Vertex p) : (Point.split v.val).coords = v.val ∧
    (Point.split v.val).blocks.length = p.tail := by
  have h := FusedTree.vertex_length v.property
  generalize v.val = r at h ⊢
  match r with
  | [] | [_] => simp at h
  | _ :: _ :: _ => exact ⟨rfl, by simpa [Point.split] using h⟩

def terminal (v : Vertex p) (a : Proof q) : TerminalExtract.Statement q :=
  ⟨p.setup, a.images, a.terminal.partials, Point.split v.val, a.wClaim, p.cap⟩

def termParams (v : Vertex p) : Params q :=
  ⟨p.setup, (Point.split v.val).blocks.length, 1, 1, p.cap⟩

def termChain (v : Vertex p) (j : Steps p v) : Challenge (termParams p v) :=
  chain (termParams p v) (fun _ => .one) j

variable (seed : Challenge p)

/-- A probe fixes the two range weights to zero. The only varying
coins are the root signs, scalar point, row, vertex and terminal signs. -/
def tape (s : Slot p) : Coins q :=
  let v := s.2.2.2.1
  let zs := List.replicate (p.tail+2) 0
  ⟨coeff p (chain p seed s.1), s.2.2.1.val, zs, FusedTree.bits q 4 s.2.1.val,
    zs, 0, 0, Point.split v.val, coeff (termParams p v) (termChain p v s.2.2.2.2)⟩

variable (st : Statement q)

def accepts (s : Slot p) (a : Proof q) : Prop :=
  a.opening = st.op ∧ p.verify st.cm st.r st.v (tape p seed s) a = true

variable (a : Slot p → Proof q) (k : Fin (p.count+1)) (i : Fin 9) (α : Scalar q)
  (v : Vertex p)

def head : Proof q := a (k, i, α, ⟨v,0⟩)

def replies (j : Steps p v) : TerminalExtract.Response q :=
  let r := (a (k, i, α, ⟨v,j⟩)).terminal
  (r.z0, r.z1)

variable (half : Fin q)

def leafTable : ℕ → Fin q :=
  let t := terminal p v (head p a k i α v)
  (TerminalExtract.extract t half (termChain p v) (replies p a k i α v)).table

/-- No witness advice is used here. Read a whole table from the observed
terminal subtree at row zero, scalar zero and the first vertex. -/
def table : FoldRows.Table p :=
  fun j => leafTable p a k 0 (zeroScalar q) (first p) half j.val

def aligned : Prop :=
  FoldRows.Canonical p (table p a k half) ∧
  (∀ l, Small st.cap (FoldRows.response p (table p a k half) l)) ∧
  ∀ j : Fin 9, ∀ b : Scalar q, ∃ tree : FusedTree.Tree q, ∀ r : Vertex p,
    (head p a k j b r).fused = FusedTree.path tree r.val ∧
    (∀ u : Steps p r,
      terminal p r (a (k,j,b,⟨r,u⟩)) = terminal p r (head p a k j b r)) ∧
    ∀ l, leafTable p a k j b r half l.val = table p a k half l

def result := extract p half (chain p seed)
  (fun j => FoldRows.response p (table p a j half))

def samePaths : Prop :=
  ∀ j, FoldRows.paths p (table p a j half) = FoldRows.paths p (table p a 0 half)

end Cryptix.CertiAkita.Quantum.Transcript
