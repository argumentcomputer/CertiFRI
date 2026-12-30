import CryptixProofs.CertiAkita.HonestTree
import CryptixProofs.CertiAkita.Success

/-!
# One-fold extraction with a finite classical answer alphabet

The public decoder and the reversible response strategy are separate.
The decoder supplies the successor table and the tree of continuations.
Once the outcomes have been read, the extractor is deterministic. We
prove an unconditional counting bound, an additive hybrid bound, and
probability-one recovery for an honest responder with sufficient caps.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.VerifierTree

open FoldExtract

variable {q : ℕ} [NeZero q] (p : Params q)
  (half third : Fin q) (hhalf : half + half = 1) (hthird : third + third + third = 1)

section Arbitrary

variable {S A : Type} [Fintype S] [Fintype A]
  (st : Statement q) (decode : A → Answer p)
  (U : Strategy S (Challenge p) A) (x : State S)

/-- An explicit unconditional lower bound. M can be replaced by any
proved uniform bound on the number of accepted response labels. -/
theorem count_lower [Nonempty A] (hx : ‖x‖ ^ 2 = 1) :
    let D := relation p st half third hhalf hthird decode
    (1 - 4 * (p.count + 1 : ℝ) * (1 - success p U D.test x)) /
        (Fintype.card A : ℝ)^p.count - probability p U D.test x (Fold.conflict D) ≤
      probability p U D.test x (Fold.recovered D half) := by
  dsimp only
  rw [sub_le_iff_le_add]
  exact (one_fold p st half hhalf third hthird decode U x hx).count_lower

/-- The additive form does not use the size of the response alphabet.
All losses are probabilities in explicitly defined finite experiments. -/
theorem hybrid_lower (hx : ‖x‖ ^ 2 = 1) :
    let D := relation p st half third hhalf hthird decode
    1 - 4 * (p.count + 1 : ℝ) * (1 - success p U D.test x)
      - (∑ k ∈ Finset.range p.count, readGap p U D.test x k)
      - probability p U D.test x (Fold.conflict D) ≤
        probability p U D.test x (Fold.recovered D half) := by
  dsimp only
  rw [sub_le_iff_le_add, sub_le_iff_le_add]
  exact (one_fold p st half hhalf third hthird decode U x hx).byHybrid

end Arbitrary

/-- The honest responder's classical answer is the challenge and its
successor table. It is finite and can be expanded without the source. -/
def replyTable (f : ℕ → Fin q) (r : Point q) (c : Challenge p) :
    Challenge p × FoldRows.Table p := (c, FoldRows.honest p f r c)

/-- This uses the same decoder, tests, state update, and probability
space as the arbitrary-prover theorem. Every source digit is recovered. -/
theorem honest_probability_one (f : ℕ → Fin q) (r : Point q) (cap : ℕ)
    (hq : 2 < q) (hc : p.Covers) (hr : r.blocks.length = p.vars)
    (hcap : 2*p.count ≤ cap) (hterminal : q / 2 ≤ p.cap) :
    let D := relation p (statement p f r cap) half third hhalf hthird (decodeTable p r)
    let U := Strategy.deterministic (replyTable p f r)
    success p U D.test initial = 1 ∧
    probability p U D.test initial (fun c a =>
      Fold.recovered D half c a ∧
      ∀ i : Fin p.count, ∀ j : Fin p.width,
        (Fold.output D half c a).source i j = Source.block p.n f i.val j.val) = 1 := by
  let D := relation p (statement p f r cap) half third hhalf hthird (decodeTable p r)
  have ok (c : Challenge p) : D.test c (replyTable p f r c) := by
    change valid p (statement p f r cap) c (decodeTable p r (c, FoldRows.honest p f r c)) half
    rw [decode_honest]
    exact honest_valid p f r cap c half hhalf hq hc hr hcap hterminal
  apply honest_probability p D.test (replyTable p f r) ok
  intro c
  let a := replyTable p f r ∘ chain p c
  have paths (k : Fin (p.count+1)) : D.paths (a k) = pathsOf p f r :=
    FoldRows.honest_paths p f r (chain p c k) hc
  have same : Fold.common D a := fun i => (paths i).trans (paths 0).symm
  constructor
  · exact (Fold.classify D half hhalf c a (fun i => ok (chain p c i))).resolve_right
      (fun contra => contra.1 same)
  · have answers : D.response ∘ a = fun k => response p f (chain p c k) :=
      funext fun k => FoldRows.honest_response p f r (chain p c k) hc
    change ∀ i j, (Fold.output D half c a).source i j = _
    rw [Fold.output, answers]
    exact extract_honest p f half hhalf _ (chain_step p c)

end Cryptix.CertiAkita.Quantum.VerifierTree
