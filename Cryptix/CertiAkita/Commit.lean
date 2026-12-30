import Cryptix.CertiAkita.Layout
import Cryptix.CertiAkita.Source

/-!
# CertiAkita's single-group commitment and fold

The public parameters fix the shape before the evaluation point is known.
The source is the full field table of arity `vars + 2`. All matrices have
one row in dimension two and use the prefix rule (35). The one-slice B
and shared D maps thus agree in this profile, as do the compression maps.
The caller supplies the already expanded public setup.
-/

namespace Cryptix.CertiAkita

structure Params (q : Nat) where
  setup : Nat → Fin q
  /-- Number of block bits. The two lowest bits select coefficient and position. -/
  vars : Nat
  /-- Base-four depth for full-field values, responses and quotients. -/
  n : Nat
  /-- Negative binary depth for both compression chains. -/
  m : Nat
  /-- Bound on the magnitude of each centered terminal coefficient. -/
  cap : Nat

namespace Params

variable {q : Nat} [NeZero q] (p : Params q)

def count := 2 ^ p.vars
def width := 2 * p.n
def aux := p.width + 2 * p.count
def layout : Layout := ⟨p.aux + 4, p.n, p.m⟩

/-- The terminal has two low bits and enough block bits to cover the witness. -/
def tail := (p.layout.size - 1).log2 - 1

omit [NeZero q] in
theorem size_le : p.layout.size ≤ 2 ^ (p.tail + 2) := by
  by_cases h : p.layout.size - 1 = 0
  · have : 0 < 2 ^ (p.tail + 2) := Nat.pow_pos (by decide)
    omega
  · have hl : (p.layout.size - 1).log2 < p.tail + 2 := by unfold tail; omega
    have := (Nat.log2_lt h).mp hl
    omega

/-- Width conditions for the two exact gadget inverses. -/
def Covers : Prop := q ≤ 4 ^ p.n ∧ q ≤ 2 ^ p.m

instance : Decidable p.Covers := inferInstanceAs (Decidable (_ ∧ _))

/-- Inner images tᵢ. -/
def inner (f : Nat → Fin q) (i : Nat) : R q :=
  R.dot p.width (R.pair p.setup) (Source.block p.n f i)

/-- Digit-innermost view of B or D, with one A row per source block. -/
def planes (x : Nat → R q) (i : Nat) : R q :=
  R.four p.n (x (i / p.n)) (i % p.n)

def raw (x : Nat → R q) : R q :=
  R.dot (p.count * p.n) (R.pair p.setup) (p.planes x)

/-- A single F or H compression step. -/
def compress (x : R q) : R q :=
  R.dot p.m (R.pair p.setup) (R.bits p.m x)

/-- Apply B or D, then both binary compression steps (§§4.5, 5.4). -/
def payload (x : Nat → R q) : R q := p.compress (p.compress (p.raw x))

/-- Public commitment. The prover retains the source table privately. -/
def commit (f : Nat → Fin q) : R q := p.payload (p.inner f)

/-- Per-block partials (57), before the block challenges. -/
def partials (f : Nat → Fin q) (r : Point q) (i : Nat) : R q :=
  Source.project p.n r.pos (Source.block p.n f i)

/-- The first opening message, binding all partials. -/
def opening (f : Nat → Fin q) (r : Point q) : R q := p.payload (p.partials f r)

/-- Apply the same block challenges to every source digit column (73). -/
def response (f : Nat → Fin q) (c : Nat → R q) (j : Nat) : R q :=
  R.dot p.count c (fun i => Source.block p.n f i j)

theorem carrier (f : Nat → Fin q) (r : Point q) (c : Nat → R q) :
    R.dot p.count c (p.partials f r) = Source.project p.n r.pos (p.response f c) :=
  (Source.project_dot p.n p.count r.pos c (Source.block p.n f)).symm

theorem consistency (f : Nat → Fin q) (c : Nat → R q) :
    R.dot p.width (R.pair p.setup) (p.response f c) = R.dot p.count c (p.inner f) :=
  R.dot_exchange p.width p.count (R.pair p.setup) c (Source.block p.n f)

/-- The actual value at the requested opening point, independent of the commitment. -/
def value (f : Nat → Fin q) (r : Point q) : Fin q := mle (r.pack :: r.pos :: r.blocks) f

theorem scalar (h : p.Covers) (f : Nat → Fin q) (r : Point q) :
    Source.eval r (p.partials f r) = value f r := Source.eval_eq p.n f r h.1

end Params
end Cryptix.CertiAkita
