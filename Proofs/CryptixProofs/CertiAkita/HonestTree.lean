import CryptixProofs.CertiAkita.VerifierTree

/-!
# Honest witnesses for all branches of the interactive tree

The same successor table supplies every row and scalar point. The table
recovered from each leaf's terminal responses agrees with it entry by
entry, including the padded region. The cap hypothesis below is a
sufficient condition for honest acceptance in this reference profile.
-/

namespace Cryptix.CertiAkita.Quantum.VerifierTree

open FoldExtract Sumcheck
open Cryptix.CertiAkita.Terminal (prove weighted images partials magnitude)

variable {q : ℕ} [NeZero q]

private theorem weighted_range (c x : ℕ → R q) (n : ℕ) :
    weighted c ((List.range n).map x) = R.dot n c x := by
  have aux (m : ℕ) (z : R q) :
      (((List.range m).map x).mapIdx fun i a => c i * a).foldr (· + ·) z =
        R.dot m c x + z := by
    induction m generalizing z with
    | zero => ext <;> simp [R.dot]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.mapIdx_append, List.foldr_append,
        ih, R.dot, R.add_assoc]
      simp
  rw [weighted, aux]
  ext <;> simp

private theorem weighted_flip (p : Params q) (c : Challenge p) (i : Fin p.count)
    (x : ℕ → R q) :
    weighted (coeff p (change p c i)) ((List.range p.count).map x) -
      weighted (coeff p c) ((List.range p.count).map x) =
      Sign.delta q (c i) * x i.val := by
  let f := fun j : Fin p.count => x j.val
  have eq (a : Challenge p) : weighted (coeff p a) ((List.range p.count).map x) =
      R.dot p.count (coeff p a) (extend f) := by
    rw [weighted_range]
    apply R.dot_congr
    intro j hj
    simp [extend, f, hj]
  rw [eq, eq, coeff_change]

def reply (st : TerminalExtract.Statement q) (w : ℕ → Fin q) (d : Challenge st.params) :
    TerminalExtract.Response q :=
  let a := prove w st.r.pos st.r.blocks.length (coeff st.params d)
  (a.z0, a.z1)

/-- Two neighboring responses from the prover recover the original
positions. No injectivity of the image matrix is required. -/
theorem terminal_block (st : TerminalExtract.Statement q) (w : ℕ → Fin q)
    (half : Fin q) (hhalf : half + half = 1) (d : Challenge st.params)
    (i : Fin st.params.count) :
    TerminalExtract.recover half (d i) (reply st w d) (reply st w (change st.params d i)) =
      (R.pair w (2*i.val), R.pair w (2*i.val+1)) := by
  apply Prod.ext
  · change Sign.inverse half (d i) *
      (weighted (coeff st.params (change st.params d i))
          ((List.range st.params.count).map fun j => R.pair w (2*j)) -
        weighted (coeff st.params d)
          ((List.range st.params.count).map fun j => R.pair w (2*j))) = _
    rw [weighted_flip, Sign.cancel half hhalf]
  · change Sign.inverse half (d i) *
      (weighted (coeff st.params (change st.params d i))
          ((List.range st.params.count).map fun j => R.pair w (2*j+1)) -
        weighted (coeff st.params d)
          ((List.range st.params.count).map fun j => R.pair w (2*j+1))) = _
    rw [weighted_flip, Sign.cancel half hhalf]

/-- Correctness of terminal recovery at every index of the committed cube
for every possible starting challenge. -/
theorem terminal_table (st : TerminalExtract.Statement q) (w : ℕ → Fin q)
    (half : Fin q) (hhalf : half + half = 1) (d : Challenge st.params)
    (j : ℕ) (hj : j < 2^(st.r.blocks.length + 2)) :
    (TerminalExtract.extract st half (chain st.params d)
      (fun k => reply st w (chain st.params d k))).table j = w j := by
  let out := TerminalExtract.extract st half (chain st.params d)
    (fun k => reply st w (chain st.params d k))
  have src (i : Fin st.params.count) :
      out.source i = (R.pair w (2*i.val), R.pair w (2*i.val+1)) := by
    dsimp only [out, TerminalExtract.extract]
    rw [chain_step, terminal_block st w half hhalf]
  rw [Nat.pow_succ, Nat.pow_succ] at hj
  change j < st.params.count * 2 * 2 at hj
  have pair (k : ℕ) (hk : k < st.params.count * 2) :
      R.pair out.table k = R.pair w k := by
    let i : Fin st.params.count := ⟨k/2, by omega⟩
    have h := TerminalExtract.table_block out i
    rw [src] at h
    rcases show k = 2*i.val ∨ k = 2*i.val+1 by dsimp [i]; omega with he | he
    · rw [he]; exact h.1
    · rw [he]; exact h.2
  have hr := congrArg R.re (pair (j/2) (by omega))
  have hi := congrArg R.im (pair (j/2) (by omega))
  dsimp only [R.pair] at hr hi
  rcases show 2*(j/2) = j ∨ 2*(j/2)+1 = j by omega with he | he
  · rw [he] at hr; exact hr
  · rw [he] at hi; exact hi

variable (p : Params q) (f : ℕ → Fin q) (r : Point q) (cap : ℕ) (c : Challenge p)

private def zeros : List (Fin q) := List.replicate (p.tail + 2) 0

private def terminalAt (w : ℕ → Fin q) (x : Point q) : TerminalExtract.Statement q :=
  ⟨p.setup, images p.setup w p.tail, partials w x.pos p.tail, x, mle x.coords w, p.cap⟩

private def honestLeaf (w : ℕ → Fin q) (rs : List (Fin q)) : Leaf q :=
  let st := terminalAt p w (Point.split rs)
  let start : Challenge st.params := fun _ => .one
  ⟨st.r, st.v, st.partials, start, fun k => reply st w (chain st.params start k)⟩

private def assemble (table : FoldRows.Table p) (w : ℕ → Fin q) : Answer p :=
  let s := fun j => mapped (w j)
  ⟨table, images p.setup w p.tail,
    fun i a => ⟨zeros p, zeros p, proveRange (zeros p) (zeros p) s, mle (zeros p) s,
      FusedTree.honestRow p r (coeff p c) a i.val w, honestLeaf p w⟩⟩

/-- The ordinary range messages at zero challenges, followed by the
prefix tree of fused messages. Only the fused tree depends on the
selected row and scalar point. -/
def honest : Answer p :=
  assemble p r c (FoldRows.honest p f r c) (p.witness f r (coeff p c))

/-- Expand a finite answer using only the table, the public point
and the sign vector. This decoder is independent of the source. -/
def decodeTable (a : Challenge p × FoldRows.Table p) : Answer p :=
  assemble p r a.1 a.2 (FoldRows.read p a.2)

theorem decode_honest :
    decodeTable p r (c, FoldRows.honest p f r c) = honest p f r c := by
  simp only [decodeTable, honest, FoldRows.read_honest]

@[simp] theorem honest_table : (honest p f r c).table = FoldRows.honest p f r c := rfl

private theorem split_point (rs : List (Fin q)) (h : rs.length = p.tail+2) :
    (Point.split rs).coords = rs ∧ (Point.split rs).blocks.length = p.tail := by
  match rs with
  | [] | [_] => simp at h
  | _ :: _ :: _ =>
    refine ⟨rfl, ?_⟩
    simpa [Point.split] using h

private def coinsAt (i : Fin 9) (a : Fin q) (x : Point q) (t : ℕ → R q) : Coins q :=
  ⟨coeff p c, a, zeros p, FusedTree.bits q 4 i.val, zeros p, 0, 0, x, t⟩

private def proofAt (i : Fin 9) (a : Fin q) (rs : List (Fin q))
    (x : Point q) (t : ℕ → R q) : Proof q :=
  let w := p.witness f r (coeff p c)
  let s := fun j => mapped (w j)
  let term := prove w x.pos x.blocks.length t
  ⟨p.opening f r, images p.setup w p.tail, proveRange (zeros p) (zeros p) s,
    mle (zeros p) s, FusedTree.path (FusedTree.honestRow p r (coeff p c) a i.val w) rs,
    mle x.coords w, ⟨partials w x.pos p.tail, term.z0, term.z1⟩⟩

private theorem proofAt_eq (i : Fin 9) (a : Fin q) (rs : List (Fin q))
    (x : Point q) (t : ℕ → R q) (hx : x.coords = rs) (hn : x.blocks.length = p.tail) :
    proofAt p f r c i a rs x t = p.prove f r (coinsAt p c i a x t) := by
  let d := coinsAt p c i a x t
  let w := p.witness f r (coeff p c)
  have hlen : rs.length = p.tail + 2 := by simp [← hx, Point.coords, hn]
  have hw : p.weights d = fun _ => 0 := by
    funext j
    simp [Params.weights, fusedWeight, d, coinsAt]
  have he : FusedTree.path (FusedTree.honestRow p r (coeff p c) a i.val w) rs =
      proveFused x.coords w (p.columns r d) (p.weights d) := by
    rw [FusedTree.honestRow, ← hlen, FusedTree.honest_path, hw, hx]
    rfl
  change proofAt p f r c i a rs x t = p.prove f r d
  unfold proofAt Params.prove
  simp only [tabulate_eq, hn]
  rw [he]
  rfl

private theorem verifies (i : Fin 9) (a : Fin q) (rs : List (Fin q))
    (x : Point q) (t : ℕ → R q) (hx : x.coords = rs) (hn : x.blocks.length = p.tail)
    (hc : p.Covers) (hr : r.blocks.length = p.vars) (hterminal : q / 2 ≤ p.cap) :
    p.verify (p.commit f) r (Params.value f r) (coinsAt p c i a x t)
      (proofAt p f r c i a rs x t) = true := by
  rw [proofAt_eq p f r c i a rs x t hx hn, Params.verify_prove_iff]
  constructor
  · refine ⟨hc, hr, ?_, ?_, ?_, hn⟩ <;> simp [coinsAt, zeros, FusedTree.bits]
  · have h (y : Fin q) : magnitude y ≤ p.cap := by
      unfold magnitude
      omega
    simp only [Cryptix.CertiAkita.Terminal.inBound, decide_eq_true_eq]
    exact ⟨h _, h _, h _, h _⟩

theorem honest_leaf (half : Fin q) (hhalf : half + half = 1) (hc : p.Covers)
    (hr : r.blocks.length = p.vars) (hterminal : q / 2 ≤ p.cap) (i : Fin 9) (a : Fin q)
    (rs : List (Fin q)) (hrs : rs ∈ FusedTree.vertices q (p.tail+2)) :
    leafOK p (statement p f r cap) c (honest p f r c) i a rs half := by
  let x := Point.split rs
  let w := p.witness f r (coeff p c)
  let st := terminalAt p w x
  let start : Challenge st.params := fun _ => .one
  obtain ⟨hx, hn⟩ := split_point p rs (FusedTree.vertex_length hrs)
  refine ⟨hx, ?_, ?_⟩
  · intro k
    let t := coeff st.params (chain st.params start k)
    exact verifies p f r c i a rs x t hx hn hc hr hterminal
  · intro j
    have hj : j.val < 2^(st.r.blocks.length + 2) := by
      change j.val < 2^((Point.split rs).blocks.length + 2)
      rw [hn]
      exact j.isLt
    exact terminal_table st w half hhalf start j.val hj

/-- A concrete accepting tree for every root challenge. The fold bound
controls the sum of signed digits and the terminal bound admits every
centered residue. These bounds allow direct witnesses at all leaves. -/
theorem honest_valid (half : Fin q) (hhalf : half + half = 1)
    (hq : 2 < q) (hc : p.Covers) (hr : r.blocks.length = p.vars)
    (hcap : 2*p.count ≤ cap) (hterminal : q / 2 ≤ p.cap) :
    valid p (statement p f r cap) c (honest p f r c) half := by
  obtain ⟨_, _, _, canon, small, _⟩ := FoldRows.honest_checked p f r cap c hq hc hr hcap
  exact ⟨hq, hc, hr, canon, small,
    fun i a _ => honest_leaf p f r cap c half hhalf hc hr hterminal i a⟩

end Cryptix.CertiAkita.Quantum.VerifierTree
