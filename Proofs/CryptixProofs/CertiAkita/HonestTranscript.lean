import CryptixProofs.CertiAkita.Transcript

/-!
# Extraction from honest individual packing-fold transcripts

Each slot receives one output of the existing interactive prover. The
terminal sibling responses determine the same bounded successor table
at every row, scalar and fused vertex of a fixed root challenge. The
source returned by extraction consists of the original committed digits.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.Transcript

open FoldExtract Sumcheck

variable {q : ℕ} [NeZero q] (p : Params q) (f : ℕ → Fin q) (r : Point q)
  (cap : ℕ) (seed : Challenge p)

/-- Ordinary proof messages only. The extractor receives no successor table. -/
def submitted (s : Slot p) : Proof q := p.prove f r (tape p seed s)

theorem submitted_accepts (s : Slot p) (hc : p.Covers) (hr : r.blocks.length = p.vars)
    (hterminal : q / 2 ≤ p.cap) :
    accepts p seed (statement p f r cap) s (submitted p f r seed s) := by
  refine ⟨rfl, ?_⟩
  change p.verify (p.commit f) r (Params.value f r) (tape p seed s)
    (p.prove f r (tape p seed s)) = true
  rw [Params.verify_prove_iff]
  constructor
  · refine ⟨hc, hr, ?_, ?_, ?_, (point p s.2.2.2.1).2⟩ <;> simp [tape, FusedTree.bits]
  · have bound (a : Fin q) : Cryptix.CertiAkita.Terminal.magnitude a ≤ p.cap := by
      unfold Cryptix.CertiAkita.Terminal.magnitude
      omega
    simp only [Cryptix.CertiAkita.Terminal.inBound, decide_eq_true_eq]
    exact ⟨bound _, bound _, bound _, bound _⟩

variable (k : Fin (p.count+1)) (i : Fin 9) (α : Scalar q) (v : Vertex p)
  (half : Fin q) (hhalf : half + half = 1)

private theorem submitted_replies :
    let st := terminal p v (head p (submitted p f r seed) k i α v)
    let w := p.witness f r (coeff p (chain p seed k))
    replies p (submitted p f r seed) k i α v = fun j =>
      VerifierTree.reply st w (chain st.params (fun _ => .one) j) := by
  dsimp only
  funext j
  let w := p.witness f r (coeff p (chain p seed k))
  let d := coeff (termParams p v) (termChain p v j)
  let pair := fun n =>
    let z := Cryptix.CertiAkita.Terminal.prove w (Point.split v.val).pos n d
    (z.z0, z.z1)
  change pair p.tail = pair (Point.split v.val).blocks.length
  rw [(point p v).2]

include hhalf in
/-- For a fixed root sign vector, every terminal subtree decodes to the
same honest witness, including all padding cells. -/
theorem submitted_leafTable (l : Fin (2^(p.tail+2))) :
    leafTable p (submitted p f r seed) k i α v half l.val =
      FoldRows.honest p f r (chain p seed k) l := by
  let st := terminal p v (head p (submitted p f r seed) k i α v)
  have hl : l.val < 2^(st.r.blocks.length + 2) := by
    change l.val < 2^((Point.split v.val).blocks.length + 2)
    rw [(point p v).2]
    exact l.isLt
  unfold leafTable
  rw [submitted_replies]
  exact VerifierTree.terminal_table st _ half hhalf (fun _ => .one) l.val hl

include hhalf in
theorem submitted_table :
    table p (submitted p f r seed) k half = FoldRows.honest p f r (chain p seed k) :=
  funext (submitted_leafTable p f r seed k 0 (zeroScalar q) (first p) half hhalf)

private theorem submitted_fused :
    (head p (submitted p f r seed) k i α v).fused =
      FusedTree.path
        (FusedTree.honestRow p r (coeff p (chain p seed k)) α.val i.val
          (p.witness f r (coeff p (chain p seed k)))) v.val := by
  let d := tape p seed (k,i,α,⟨v,0⟩)
  let w := p.witness f r (coeff p (chain p seed k))
  have hw : p.weights d = fun _ => 0 := by
    funext j
    simp [Params.weights, fusedWeight, d, tape]
  have hm : (head p (submitted p f r seed) k i α v).fused =
      proveFused (Point.split v.val).coords w (p.columns r d) (p.weights d) := by
    simp only [head, submitted, Params.prove, tabulate_eq]
    rfl
  have path (xs : List (Fin q)) (hx : xs.length = p.tail + 2) (m : ℕ → Fin q) :
      FusedTree.path (FusedTree.honest (p.tail+2) w m (fun _ => 0)) xs =
        proveFused xs w m (fun _ => 0) := by
    rw [← hx, FusedTree.honest_path]
  rw [hm, FusedTree.honestRow, path v.val (FusedTree.vertex_length v.property),
    hw, (point p v).1]
  rfl

include hhalf in
theorem submitted_aligned (hq : 2 < q) (hc : p.Covers) (hr : r.blocks.length = p.vars)
    (hcap : 2*p.count ≤ cap) :
    aligned p (statement p f r cap) (submitted p f r seed) k half := by
  obtain ⟨_, _, _, canon, small, _⟩ :=
    FoldRows.honest_checked p f r cap (chain p seed k) hq hc hr hcap
  unfold aligned
  rw [submitted_table p f r seed k half hhalf]
  refine ⟨canon, small, ?_⟩
  intro j b
  refine ⟨FusedTree.honestRow p r (coeff p (chain p seed k)) b.val j.val
    (p.witness f r (coeff p (chain p seed k))), ?_⟩
  intro u
  exact ⟨submitted_fused p f r seed k j b u, fun _ => rfl,
    submitted_leafTable p f r seed k j b u half hhalf⟩

include hhalf in
theorem submitted_samePaths (hc : p.Covers) :
    samePaths p (submitted p f r seed) half := by
  intro j
  rw [submitted_table p f r seed j half hhalf, submitted_table p f r seed 0 half hhalf,
    FoldRows.honest_paths p f r _ hc, FoldRows.honest_paths p f r _ hc]

include hhalf in
/-- Extraction on the actual submitted proof family recovers the source
digits of every block, independently of the initial sign vector. -/
theorem submitted_source (hc : p.Covers) (i : Fin p.count) (j : Fin p.width) :
    (result p seed (submitted p f r seed) half).source i j = Source.block p.n f i.val j.val := by
  have hz :
      (fun a => FoldRows.response p (table p (submitted p f r seed) a half)) =
      (fun a => response p f (chain p seed a)) := by
    funext a
    rw [submitted_table p f r seed a half hhalf, FoldRows.honest_response p f r _ hc]
  rw [result, hz]
  exact extract_honest p f half hhalf (chain p seed) (chain_step p seed) i j

end Cryptix.CertiAkita.Quantum.Transcript
