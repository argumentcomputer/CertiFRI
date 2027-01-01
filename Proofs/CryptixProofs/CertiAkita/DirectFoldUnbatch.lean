import CryptixProofs.CertiAkita.DirectFoldProjection

/-!
# Reading the two affine systems from the same verifier record

The translation belongs only to the first projection. The five
lane values were removed earlier, so they cannot influence the
right hand side of any lower equation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims)
open DigitCheck (Shape)

def setup : Instance → Array F
  | .source _ _ s | .carried _ _ s => s

def mainPart (w : ℕ → L) : Instance → List E → L
  | .source h _ s => sourceWeight w h s
  | .carried h _ s => carriedWeight w h s

def bias (w : ℕ → L) : Instance → L
  | .source h _ s => translation w h s
  | .carried _ _ _ => 0

def expected : Instance → Row → L
  | .source h _ _ => want h.q.value h.cm h.opening
  | .carried h _ _ => want h.previous.value h.previous.cm h.opening

def weight (w : ℕ → L) (t : Instance) (xs : List E) :=
  mainPart w t xs + binary w (setup t) (bit xs t.layout.rows)

theorem matrix (w : ℕ → L) (t : Instance) (xs : List E) :
    Pick w 0 (fun a => t.matrix a xs) (weight w t xs) := by
  cases t with
  | source h c s =>
    unfold weight
    rw [Instance.layout,(DigitCheck.first_shape h.x.profile).2.2.2.1]
    exact Pick.source w h c s xs
  | carried h c s =>
    unfold weight
    rw [Instance.layout,(DigitCheck.second_shape h.a).2.2.2.2]
    exact Pick.carried w h c s xs

theorem target (r : Row) (t : Instance) :
    Pick (selectRow r) 0 t.target (expected t r - bias (selectRow r) t) := by
  cases t with
  | source h c s =>
    rw [expected,← public_at]
    exact Pick.target₁ (selectRow r) h c s
  | carried h c s =>
    rw [expected,← public_at,bias,sub_zero]
    exact Pick.target₂ (selectRow r) h c s

theorem residual (t : Instance) (u : Array F) (r : Row) (p : Probe (selectRow r)) :
    p.read (t.residual u) =
      against t.layout u (weight (selectRow r) t) -
        (expected t r - bias (selectRow r) t) := by
  rw [← collect _ _ _ (matrix (selectRow r) t) p,← (target r t).read p,← map_sub]
  rfl

theorem at_row (t : Instance) (u : Array F) (r : Row) :
    (∀ p : Probe (selectRow r), p.read (t.residual u) = 0) ↔
      against t.layout u (weight (selectRow r) t) + bias (selectRow r) t = expected t r := by
  obtain ⟨p⟩ := available (selectRow r)
  constructor
  · intro h
    have e := h p
    rw [residual,sub_eq_zero] at e
    exact eq_sub_iff_add_eq.mp e
  · intro h q
    rw [residual,sub_eq_zero]
    exact eq_sub_iff_add_eq.mpr h

theorem unbatch (t : Instance) (u : Array F) :
    t.MatrixHolds u ↔ ∀ r, against t.layout u (weight (selectRow r) t) +
      bias (selectRow r) t = expected t r := by
  have zero : t.MatrixHolds u ↔ ∀ a, t.residual u a = 0 := by
    simp only [Instance.MatrixHolds,Instance.residual,sub_eq_zero]
  rw [zero,separates _ (t.residual_degree u)]
  exact forall_congr' (at_row t u)

end Cryptix.CertiAkita.Direct.Product.Fold
