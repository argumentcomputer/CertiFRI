import CryptixProofs.CertiAkita.DirectProductReadout

/-!
# The direct verifier's two product instances

Only the evaluation of the private column uses the registered array.
The public target and final multiplier are the actual functions of
the accepting byte reader. The lower coefficient identities are kept
distinct from the five signed-digit lane claims.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape shape lanes Opened)
open QuadSuccessor.Radix16
open QuadCube (cube LowDegree)
open QuadRound (Wrong beginAt)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

inductive Instance where
  | source (h : Reduction.Header) (c : Claims) (setup : Array F)
  | carried (h : Second.Header) (c : Claims) (setup : Array F)

namespace Instance

def layout : Instance → Shape
  | .source h _ _ => shape .first h.x.profile
  | .carried h _ _ => shape .second h.a

def claims : Instance → Claims
  | .source _ c _ | .carried _ c _ => c

def image : Instance → Image
  | .source h _ _ => h.next
  | .carried h _ _ => h.next

variable {κ : Type} [ShellTape κ]

def initial : Instance → E → E
  | .source h c s, a => Reduction.Projection.target (first h c s a)
  | .carried h c s, a => Second.target (second h c s a)

def publicWeight : Instance → E → List E → E
  | .source h c s, a => Reduction.Projection.evaluate (first h c s a)
  | .carried h c s, a => evalSecond (second h c s a)

def target : Instance → E → E
  | .source h c s, a => target₁ (first h c s a)
  | .carried h c s, a => target₂ (second h c s a)

def matrix : Instance → E → List E → E
  | .source h c s, a => matrix₁ (first h c s a)
  | .carried h c s, a => matrix₂ (second h c s a)

variable (p : Instance)

theorem target_split (a : E) :
    p.initial a = p.target a - reported (bank a) p.claims := by cases p <;> rfl

theorem weight_split (a : E) (xs : List E) :
    p.publicWeight a xs = p.matrix a xs - checkWeight (bank a) p.claims xs p.layout.rows := by
  cases p with
  | source h c s =>
    rw [layout,(DigitCheck.first_shape h.x.profile).2.2.2.1]
    exact split_first (first h c s a) xs
  | carried h c s =>
    rw [layout,(DigitCheck.second_shape h.a).2.2.2.2]
    exact split_second (second h c s a) xs

theorem target_degree : Degree 1888 p.target := by
  cases p with
  | source h c s => exact target_first h c s variable_degree
  | carried h c s => exact target_second h c s variable_degree

theorem matrix_degree {t n : ℕ} {a : E → E} {xs : E → List E}
    (alpha : Degree t a) (point : Path n xs) :
    Degree (1888*t+n) (fun x => p.matrix (a x) (xs x)) := by
  cases p with
  | source h c s => exact weights_first h c s alpha point
  | carried h c s => exact weights_second h c s alpha point

theorem weight_degree (a : E) (ys zs : List E) :
    Degree 1 (fun x => p.publicWeight a (ys ++ [x] ++ zs)) := by
  simp only [weight_split]
  exact (p.matrix_degree (fixed 0 a) (Path.line ys zs)).sub
    (check_degree (bank a) p.claims p.layout.rows (Path.line ys zs))

def column (u : Array F) : Fusion.Column (p.layout.n+2) := fun i => cell u i.val

def table (u : Array F) (a : E) (xs : List L) :=
  model (p.publicWeight a (real xs)) * Fusion.eval (p.column u) xs

def goal (u : Array F) (a : E) : QuadRound.Target :=
  ⟨p.layout.n+2,p.initial a,p.table u a⟩

def MatrixHolds (u : Array F) :=
  ∀ a : E, weighted p.layout u (p.matrix a) = model (p.target a)

def Holds (u : Array F) := p.MatrixHolds u ∧ Opened p.layout u p.claims

theorem initial_sum (u : Array F) (a : E) :
    cube (p.table u a) (p.layout.n+2) [] = weighted p.layout u (p.publicWeight a) := by
  rw [RangeSum.enumerate]
  simp only [table,Fusion.eval_bits,weighted,corner,column]

theorem restrict_weight (a : E) (xs ys : List L) :
    ∃ f : Polynomial L, f.natDegree ≤ 1 ∧
      ∀ r : L, f.eval r = model (p.publicWeight a (real (xs ++ [r] ++ ys))) := by
  obtain ⟨f,degree,ev⟩ := p.weight_degree a (real xs) (real ys)
  refine ⟨f,degree,fun r => ?_⟩
  obtain ⟨x,rfl⟩ := QuadField.model_surjective r
  have eq : real (xs ++ [model x] ++ ys) = real xs ++ [x] ++ real ys := by
    simp only [real,List.map_append,List.map_cons,List.map_nil]
    rw [show QuadField.equiv.symm (model x) = x from QuadField.equiv.symm_apply_apply x]
  rw [eq]
  exact ev x

theorem restrict_total (a : E) (u : Array F) (xs : List L) (k : ℕ) (ys : List L) :
    ∃ f : Polynomial L, f.natDegree ≤ 2 ∧
      ∀ r : L, f.eval r = cube (p.table u a) k (xs ++ [r] ++ ys) := by
  induction k generalizing ys with
  | zero =>
    obtain ⟨f,hf,ef⟩ := p.restrict_weight a xs ys
    obtain ⟨g,hg,eg⟩ := Fusion.restriction (p.column u) xs ys
    exact ⟨f*g,Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg),
      fun r => by rw [Polynomial.eval_mul,ef,eg,cube,table]⟩
  | succ k ih =>
    obtain ⟨f,hf,ef⟩ := ih (ys ++ [0])
    obtain ⟨g,hg,eg⟩ := ih (ys ++ [1])
    refine ⟨f+g,(Polynomial.natDegree_add_le _ _).trans (max_le hf hg),?_⟩
    intro r
    rw [Polynomial.eval_add,ef,eg,cube]
    simp only [List.append_assoc]

theorem low (u : Array F) (a : E) : LowDegree (p.goal u a).n (p.goal u a).table := by
  intro xs k _
  simpa only [goal,List.append_nil] using p.restrict_total a u xs k []

end Instance
end Cryptix.CertiAkita.Direct.Product
