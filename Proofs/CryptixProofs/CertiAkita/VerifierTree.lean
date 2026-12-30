import CryptixProofs.CertiAkita.Verifier
import Cryptix.CertiAkita.Replay

/-!
# A nonterminal answer certified by actual interactive verifier calls

The tree fixes one successor table and its images. For every selected
row and scalar point the fused messages are indexed by the previous
Boolean challenges. Every leaf keeps its disclosed partials fixed
while the terminal challenges vary. The table reconstructed from the
terminal responses must agree with the supplied table at every live
and padded address. There is no input asserting an MLE or row equality.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.VerifierTree

open FoldExtract

variable {q : ℕ}

structure Leaf (q : ℕ) where
  point : Point q
  wClaim : Fin q
  partials : List (R q)
  start : Fin (2^point.blocks.length) → Sign
  replies : Fin (2^point.blocks.length + 1) → TerminalExtract.Response q

structure Node (q : ℕ) where
  tau0 : List (Fin q)
  virt : List (Fin q)
  range : List (Sumcheck.RangeMsg q)
  sClaim : Fin q
  tree : FusedTree.Tree q
  leaf : List (Fin q) → Leaf q

structure Answer (p : Params q) where
  table : FoldRows.Table p
  images : List (R q)
  node : Fin 9 → Fin q → Node q

variable [NeZero q] (p : Params q) (st : Statement q) (c : Challenge p)
  (b : Answer p) (i : Fin 9) (α : Fin q) (rs : List (Fin q))

def prefixAt : Terminal.Prefix q :=
  let t := b.node i α
  let l := t.leaf rs
  ⟨p, st.cm, st.r, st.v,
    ⟨coeff p c, α, t.tau0, FusedTree.bits q 4 i.val, t.virt, 0, 0, l.point, fun _ => 0⟩,
    ⟨st.op, b.images, t.range, t.sClaim, FusedTree.path t.tree rs, l.wClaim,
      ⟨l.partials, 0, 0⟩⟩⟩

def leafOK (half : Fin q) : Prop :=
  let l := (b.node i α).leaf rs
  let u := prefixAt p st c b i α rs
  let ts := chain u.statement.params l.start
  l.point.coords = rs ∧
  (∀ k, u.verifies (ts k) (l.replies k)) ∧
  (∀ j : Fin (2^(p.tail+2)),
    (TerminalExtract.extract u.statement half ts l.replies).table j.val = b.table j)

def valid (half : Fin q) : Prop :=
  2 < q ∧ p.Covers ∧ st.r.blocks.length = p.vars ∧ FoldRows.Canonical p b.table ∧
  (∀ j, Small st.cap (FoldRows.response p b.table j)) ∧
  ∀ j : Fin 9, ∀ a ∈ FoldRows.points q,
    ∀ r ∈ FusedTree.vertices q (p.tail+2), leafOK p st c b j a r half

instance (half : Fin q) : Decidable (leafOK p st c b i α rs half) := by
  unfold leafOK Terminal.Prefix.verifies
  infer_instance

instance (half : Fin q) : Decidable (valid p st c b half) := by
  unfold valid
  infer_instance

variable (half : Fin q) (hhalf : half + half = 1)

include hhalf in
/-- Terminal extraction forces the claimed leaf value for the common
table. The individual checks alone would only give the scalar of the
disclosed partials. -/
theorem leaf_value (hrs : rs ∈ FusedTree.vertices q (p.tail+2))
    (h : leafOK p st c b i α rs half) :
    ((b.node i α).leaf rs).wClaim = mle rs (FoldRows.read p b.table) := by
  let l := (b.node i α).leaf rs
  let u := prefixAt p st c b i α rs
  let ts := chain u.statement.params l.start
  let out := TerminalExtract.extract u.statement half ts l.replies
  obtain ⟨hp, hv, hw⟩ := h
  have ok : TerminalExtract.WeakOpening u.statement out :=
    TerminalExtract.extract_correct _ half hhalf ts l.replies
      (chain_step _ _) (fun k => u.terminal (hv k))
  have he : mle l.point.coords out.table = l.wClaim := ok.2.2.1
  rw [show l.point.coords = rs from hp] at he
  refine he.symm.trans (mle_congr rs ?_)
  intro j hj
  rw [FusedTree.vertex_length hrs] at hj
  simpa only [FoldRows.read, hj, ↓reduceDIte] using hw ⟨j,hj⟩

include hhalf in
/-- From actual accepted responses, via the terminal and the fused
sum-check tree, to the nine scalar row checks on a fixed table. -/
theorem checked (h : valid p st c b half) : FoldRows.Checked p st c b.table := by
  obtain ⟨hq, hc, hr, can, cap, leaves⟩ := h
  refine ⟨hq, hc, hr, can, cap, ?_⟩
  intro j a ha
  apply FusedTree.row_of_verify p st.cm st.op st.r st.v (coeff p c) a j.val
    (FoldRows.read p b.table) (b.node j a).tree j.isLt
  · intro n hn
    simp [FoldRows.read, Nat.not_lt.mpr hn]
  · intro r hmem
    let l := (b.node j a).leaf r
    let u := prefixAt p st c b j a r
    let ts := chain u.statement.params l.start
    let z := l.replies 0
    have e := leaves j a ha r hmem
    exact ⟨{u.coins with terminal := coeff u.statement.params (ts 0)},
      {u.proof with terminal := ⟨l.partials,z.1,z.2⟩}, rfl, rfl, rfl, rfl, rfl,
      e.1, rfl, rfl, leaf_value p st c b j a r half hhalf hmem e, e.2.1 0⟩

variable {A S : Type} (third : Fin q) (hthird : third + third + third = 1)

/-- A classical readout label encodes a table and a complete response
family. Its validity is checked against the given statement and challenge. -/
def relation (hhalf : half + half = 1) (hthird : third + third + third = 1)
    (decode : A → Answer p) : Fold.Relation p st A where
  test d a := valid p st d (decode a) half
  paths a := FoldRows.paths p (decode a).table
  response a := FoldRows.response p (decode a).table
  valid d a h := FoldRows.branch p st d (decode a).table half third hhalf hthird
    (checked p st d (decode a) half hhalf h)

/-- A quantum prover answering with full checked branches. The probability
distribution is generated by the challenge chain and the unitaries. The
conclusion concerns the particular deterministic weak opening computed
from those answers, with a separate term for disagreeing paths. -/
theorem one_fold [Fintype S] [Fintype A] (decode : A → Answer p)
    (U : Strategy S (Challenge p) A) (x : State S) (hx : ‖x‖ ^ 2 = 1) :
    let D := relation p st half third hhalf hthird decode
    Estimates p U (fun d a => valid p st d (decode a) half) x
      (probability p U D.test x (Fold.recovered D half) +
       probability p U D.test x (Fold.conflict D)) :=
  Fold.extraction (relation p st half third hhalf hthird decode) U x hx half hhalf

end Cryptix.CertiAkita.Quantum.VerifierTree
