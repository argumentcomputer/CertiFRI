import CryptixProofs.CertiAkita.Extraction
import Cryptix.CertiAkita.FusedTree

/-!
# Concrete verifier predicates for the quantum experiment

The terminal statement fixes everything up to the last challenge. Each
query supplies only its two terminal response elements. The packing
statement instead uses an explicit successor table checked at four
ring-switching points. It describes a certified branch, which is
stronger evidence than a single execution of the scalar sum-checks.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum

open FoldExtract
open scoped Classical

variable {q : ℕ} [NeZero q] {S : Type} [Fintype S]

namespace Terminal

/-- Freeze the prefix of an interactive proof. The terminal challenge
and both terminal response fields of the templates are overwritten. -/
structure Prefix (q : ℕ) where
  p : Params q
  cm : R q
  point : Point q
  value : Fin q
  coins : Coins q
  proof : Proof q

namespace Prefix

variable (b : Prefix q)

def statement : TerminalExtract.Statement q :=
  ⟨b.p.setup, b.proof.images, b.proof.terminal.partials, b.coins.finalPoint,
    b.proof.wClaim, b.p.cap⟩

def verifies (c : Challenge b.statement.params) (a : TerminalExtract.Response q) : Prop :=
  b.p.verify b.cm b.point b.value
    { b.coins with terminal := coeff b.statement.params c }
    { b.proof with terminal := ⟨b.proof.terminal.partials, a.1, a.2⟩ } = true

theorem terminal {c : Challenge b.statement.params} {a : TerminalExtract.Response q}
    (h : b.verifies c a) : TerminalExtract.check b.statement c a = true := by
  unfold verifies Params.verify at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- A unit determinant gives at most one accepting response for every
challenge, without any assumption about measuring the response. -/
theorem at_most_one (inv : R q) (hu : inv * TerminalExtract.determinant b.statement = ⟨1,0⟩) :
    Strategy.Multiplicity b.verifies 1 := by
  intro c
  apply Finset.card_le_one.mpr
  intro z hz z' hz'
  exact TerminalExtract.unique b.statement inv hu c z z'
    (b.terminal (Finset.mem_filter.mp hz).2) (b.terminal (Finset.mem_filter.mp hz').2)

variable (U : Strategy S (Challenge b.statement.params) (TerminalExtract.Response q))
  (x : State S)

/-- The success probability counts *only* histories that reconstruct
the fixed incoming terminal images, partials, and witness evaluation. -/
theorem extraction (hx : ‖x‖ ^ 2 = 1) (half : Fin q) (hhalf : half + half = 1) :
    Estimates b.statement.params U b.verifies x
      (probability b.statement.params U b.verifies x (recovered b.statement half)) := by
  rw [probability_eq]
  · exact estimates _ _ _ _ hx
  · intro c a h
    exact TerminalExtract.extract_correct b.statement half hhalf _ a
      (chain_step b.statement.params c) (fun i => b.terminal (h i))

/-- High-acceptance extraction for the terminal challenge of the full
interactive verifier. The determinant condition is local to this prefix. -/
theorem unit_bound (hx : ‖x‖ ^ 2 = 1) (half : Fin q) (hhalf : half + half = 1)
    (inv : R q) (hu : inv * TerminalExtract.determinant b.statement = ⟨1,0⟩) :
    1 - 4 * (b.statement.params.count + 1 : ℝ) *
        (1 - success b.statement.params U b.verifies x) ≤
      probability b.statement.params U b.verifies x (recovered b.statement half) := by
  simpa only [Nat.cast_one, one_pow, one_mul, baseline] using
    (b.extraction U x hx half hhalf).byCount 1 (b.at_most_one inv hu)

end Prefix
end Terminal

namespace Fold

variable (p : Params q) (st : Statement q) (half third : Fin q)
  (hhalf : half + half = 1) (hthird : third + third + third = 1)

def rows (hhalf : half + half = 1) (hthird : third + third + third = 1) :
    Relation p st (FoldRows.Table p) where
  test := FoldRows.Checked p st
  paths := FoldRows.paths p
  response := FoldRows.response p
  valid c w := FoldRows.branch p st c w half third hhalf hthird

variable (U : Strategy S (Challenge p) (FoldRows.Table p)) (x : State S)

/-- Exact meaning of an accepted table in terms of the existing fused
checker. All the leaves and all the scalar points share that table. -/
theorem rows_iff (c : Challenge p) (w : FoldRows.Table p) :
    (rows p st half third hhalf hthird).test c w ↔ ∃ t, FusedTree.accepts p st c w t :=
  (FusedTree.checked_iff p st c w).symm.trans (FusedTree.accepts_iff p st c w).symm

/-- A concrete one-fold extractor. Each measured answer is a finite
successor table. A disagreement must present two different authenticated
paths for the same statement. -/
theorem rows_extraction (hx : ‖x‖ ^ 2 = 1) :
    let D := rows p st half third hhalf hthird
    Estimates p U (FoldRows.Checked p st) x
      (probability p U D.test x (recovered D half) + probability p U D.test x (conflict D)) :=
  extraction (rows p st half third hhalf hthird) U x hx half hhalf

/-- Expose both outstanding costs in the probability of extracting a
valid weak opening, without assuming away disagreement or disturbance. -/
theorem rows_lower_bound (hx : ‖x‖ ^ 2 = 1) :
    let D := rows p st half third hhalf hthird
    1 - 4 * (p.count + 1 : ℝ) * (1 - success p U D.test x)
      - (∑ k ∈ Finset.range p.count, readGap p U D.test x k)
      - probability p U D.test x (conflict D) ≤
        probability p U D.test x (recovered D half) := by
  dsimp only
  rw [sub_le_iff_le_add, sub_le_iff_le_add]
  exact (rows_extraction p st half third hhalf hthird U x hx).byHybrid

end Fold
end Cryptix.CertiAkita.Quantum
