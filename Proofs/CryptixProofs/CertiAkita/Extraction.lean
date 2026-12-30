import CryptixProofs.CertiAkita.ChainExperiment
import Cryptix.CertiAkita.TerminalExtract

/-!
# Quantum extraction at an Akita challenge

The terminal game runs the executable terminal verifier on each response.
At a nonterminal, the answer must furnish a checked fold branch. Its two
authenticated paths are part of the answer and can depend on the challenge.
We account for disagreements explicitly. Getting branch certificates from
an arbitrary successful continuation is a separate proof obligation.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum

open FoldExtract
open scoped Classical

variable {q : ℕ}

instance : Fintype (R q) :=
  Fintype.ofEquiv (Fin q × Fin q)
    ⟨fun x => ⟨x.1, x.2⟩, fun x => (x.re, x.im), fun _ => rfl, fun _ => rfl⟩

instance (p : Params q) : Fintype (Paths p) :=
  Fintype.ofEquiv ((Fin p.count → R q) × (Fin p.count → R q))
    ⟨fun x => ⟨x.1, x.2⟩, fun x => (x.t, x.e), fun _ => rfl, fun _ => rfl⟩

variable {S A : Type} [Fintype S]

/-- Two alternative estimates for the *same* recorded extraction game.
The count estimate is unconditional with M equal to the alphabet size.
The second keeps the single-measurement distinguishing terms visible. -/
structure Estimates (p : Params q) [Fintype A] (U : Strategy S (Challenge p) A)
    (V : Challenge p → A → Prop) (x : State S) (t : ℝ) : Prop where
  mass : 0 ≤ t ∧ t ≤ 1
  byCount : ∀ M : ℕ, Strategy.Multiplicity V M → baseline p U V x ≤ (M : ℝ)^p.count * t
  byHybrid : baseline p U V x ≤ t + ∑ k ∈ Finset.range p.count, readGap p U V x k

theorem estimates (p : Params q) [Fintype A] (U : Strategy S (Challenge p) A)
    (V : Challenge p → A → Prop) (x : State S) (hx : ‖x‖ ^ 2 = 1) :
    Estimates p U V x (allAnswers p U V x) :=
  ⟨allAnswers_bounds p U V x hx, fun _ h => count_bound p U V x hx h, hybrid_bound p U V x hx⟩

variable [NeZero q]

namespace Terminal

open TerminalExtract

variable (st : TerminalExtract.Statement q)

/-- The images, point, value and partials are fixed before any fold challenges. -/
def test (c : Challenge st.params) (a : TerminalExtract.Response q) : Prop :=
  check st c a = true

def recovered (half : Fin q) (c : Challenge st.params)
    (a : Fin (st.params.count+1) → TerminalExtract.Response q) : Prop :=
  TerminalExtract.WeakOpening st (TerminalExtract.extract st half (chain st.params c) a)

variable (U : Strategy S (Challenge st.params) (TerminalExtract.Response q)) (x : State S)

theorem correct (half : Fin q) (hhalf : half + half = 1) :
    probability st.params U (test st) x (recovered st half) =
      allAnswers st.params U (test st) x := by
  apply probability_eq
  exact fun c a h => TerminalExtract.extract_correct st half hhalf _ a
    (chain_step st.params c) h

/-- One copy of the prefix state and B+1 terminal queries. Every
nonzero success branch yields the claimed MLE, both original lists
and the scaled coefficient bounds of the executable terminal. -/
theorem extraction (hx : ‖x‖ ^ 2 = 1) (half : Fin q) (hhalf : half + half = 1) :
    Estimates st.params U (test st) x
      (probability st.params U (test st) x (recovered st half)) := by
  rw [correct st U x half hhalf]
  exact estimates _ _ _ _ hx

end Terminal

namespace Fold

/-- A recorded answer can be a table or a direct certificate. In each
case, the deterministic check must imply the two exact fold equations. -/
structure Relation (p : Params q) (st : Statement q) (A : Type) where
  test : Challenge p → A → Prop
  paths : A → Paths p
  response : A → Response p
  valid : ∀ c a, test c a → Branch p st (paths a) c (response a)

def direct (p : Params q) (st : Statement q) : Relation p st (Paths p × Response p) where
  test c a := Branch p st a.1 c a.2
  paths := Prod.fst
  response := Prod.snd
  valid _ _ h := h

variable {p : Params q} {st : Statement q} (D : Relation p st A)

def common (a : Fin (p.count+1) → A) : Prop :=
  ∀ i, D.paths (a i) = D.paths (a 0)

/-- An inconsistent family includes actual accepted paths to the same
public payloads. The cost of this event is kept in the conclusion. -/
def conflict (_c : Challenge p) (a : Fin (p.count+1) → A) : Prop :=
  ¬common D a ∧ ∀ i, PathOK p st (D.paths (a i))

def output (half : Fin q) (c : Challenge p) (a : Fin (p.count+1) → A) :=
  FoldExtract.extract p half (chain p c) (D.response ∘ a)

/-- Read the paths from the first observed answer. The extractor has
no advice containing the hidden source table. -/
def recovered (half : Fin q) (c : Challenge p) (a : Fin (p.count+1) → A) : Prop :=
  common D a ∧
  WeakOpening p st (D.paths (a 0)) (output D half c a) ∧
  Params.value (output D half c a).table st.r = st.v

theorem classify (half : Fin q) (hhalf : half + half = 1) (c : Challenge p)
    (a : Fin (p.count+1) → A) (valid : ∀ i, D.test (chain p c i) (a i)) :
    recovered D half c a ∨ conflict D c a := by
  have hb := fun i => D.valid _ _ (valid i)
  by_cases same : common D a
  · have hw : WeakOpening p st (D.paths (a 0)) (output D half c a) := by
      apply FoldExtract.extract_correct p st _ half hhalf _ _ (chain_step p c)
      intro i
      rw [← same i]
      exact hb i
    exact .inl ⟨same, hw, weak_value p st _ _ hw⟩
  · exact .inr ⟨same, fun i => (hb i).1⟩

variable [Fintype A] (U : Strategy S (Challenge p) A) (x : State S)

theorem partition (half : Fin q) (hhalf : half + half = 1) :
    probability p U D.test x (recovered D half) + probability p U D.test x (conflict D) =
      allAnswers p U D.test x := by
  unfold probability allAnswers
  rw [← average_add]
  apply congrArg (average p)
  funext c
  unfold Strategy.event Strategy.mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : U.path D.test (chain p c) a x = 0
  · simp [h]
  have valid := U.path_valid D.test _ _ _ h
  rcases classify D half hhalf c a valid with good | bad
  · have no : ¬conflict D c a := fun hc => hc.1 good.1
    simp [good, no]
  · have no : ¬recovered D half c a := fun hg => bad.1 hg.1
    simp [no, bad]

/-- A weak opening or an explicitly counted path disagreement. The
measurement probabilities use the same state throughout the chain. -/
theorem extraction (hx : ‖x‖ ^ 2 = 1) (half : Fin q) (hhalf : half + half = 1) :
    Estimates p U D.test x (probability p U D.test x (recovered D half) +
      probability p U D.test x (conflict D)) := by
  rw [partition D U x half hhalf]
  exact estimates _ _ _ _ hx

end Fold
end Cryptix.CertiAkita.Quantum
