import CryptixProofs.CertiAkita.QuadSuccessorLinearBatch

/-!
# One degree-two product sum-check for the remaining relations

The number of variables is 28 or 29, so the flat evaluation here
allows an odd dimension. The final two evaluations consist of the
public weight polynomial and one private witness opening.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

open QuadField (p K L F scalar model)
open QuadRoot (Profile Key Row)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (G T contract recover liftCarrier)
open QuadFold (Issue point)
open LinkPath (Hash)
open RangeSum (Claims Opened)

open QuadField (E)
open QuadCube (basis cube LowDegree)
open Polynomial (C X)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

variable {n : ℕ}

abbrev Column (n : ℕ) := Fin (2^n) → L

def eval (v : Column n) (xs : List L) := ∑ i, basis xs i.val * v i

def product (w v : Column n) (xs : List L) := eval w xs * eval v xs

theorem eval_bits (v : Column n) (i : Fin (2^n)) :
    eval v (RangeSum.bits n i.val) = v i := by
  unfold eval
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [RangeSum.basis_bits _ _ _ i.isLt i.isLt,ite_eq_left rfl,one_mul]
  · intro k _ ne
    rw [RangeSum.basis_bits _ _ _ i.isLt k.isLt,ite_eq_right (fun eq => ne (Fin.ext eq.symm)),zero_mul]

theorem total (w v : Column n) : cube (product w v) n [] = ∑ i, w i * v i := by
  rw [RangeSum.enumerate]
  simp only [product,eval_bits]

theorem restriction (v : Column n) (xs ys : List L) :
    ∃ f : Polynomial L, f.natDegree ≤ 1 ∧ ∀ r, f.eval r = eval v (xs ++ [r] ++ ys) := by
  refine ⟨∑ i, QuadCube.basisPoly xs ys i.val * C (v i),?_,?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C,add_zero]
    exact QuadCube.basisPoly_degree ..
  · intro r
    simp only [eval,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      QuadCube.basisPoly_eval]

theorem partial_degree (w v : Column n) (xs : List L) (k : ℕ) (ys : List L) :
    ∃ f : Polynomial L, f.natDegree ≤ 2 ∧
      ∀ r, f.eval r = cube (product w v) k (xs ++ [r] ++ ys) := by
  induction k generalizing ys with
  | zero =>
    obtain ⟨f,hf,ef⟩ := restriction w xs ys
    obtain ⟨g,hg,eg⟩ := restriction v xs ys
    exact ⟨f*g,Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg),
      fun r => by rw [Polynomial.eval_mul,ef,eg,cube,product]⟩
  | succ k ih =>
    obtain ⟨f,hf,ef⟩ := ih (ys ++ [0])
    obtain ⟨g,hg,eg⟩ := ih (ys ++ [1])
    refine ⟨f+g,(Polynomial.natDegree_add_le _ _).trans (max_le hf hg),?_⟩
    intro r
    rw [Polynomial.eval_add,ef,eg,cube]
    simp only [List.append_assoc]

theorem degree (w v : Column n) : LowDegree n (product w v) := by
  intro xs k _
  simpa only [List.append_nil] using partial_degree w v xs k []

namespace Instance

def poly (t : Instance) (u : Array F) : Polynomial L :=
  ∑ i : Fin 1894, C (t.error u (order.symm i)) * X^i.val

theorem poly_eval (t : Instance) (u : Array F) (α : L) : (t.poly u).eval α = t.batch α u := by
  simp only [poly,batch,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_comm]

theorem poly_degree (t : Instance) (u : Array F) : (t.poly u).natDegree ≤ 1893 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ i.val).trans (Nat.le_of_lt_succ i.isLt)

theorem poly_zero (t : Instance) (u : Array F) : t.poly u = 0 ↔ t.Holds u := by
  rw [holds_iff]
  constructor
  · intro h j
    have coeff (i : Fin 1894) : (t.poly u).coeff i.val = t.error u (order.symm i) := by
      simp [poly,Fin.val_inj]
    have eq := coeff (order j)
    rw [h,Polynomial.coeff_zero,Equiv.symm_apply_apply] at eq
    exact eq.symm
  · intro ok
    simp [poly,ok]

def column (t : Instance) (u : Array F) : Column (Radix16.variables t.profile) :=
  fun i => algebraMap K L (scalar (u.getD i.val 0))

def test (t : Instance) (u : Array F) (α : L) : QuadRound.Target :=
  ⟨Radix16.variables t.profile,QuadField.equiv.symm (t.target α),
    product (t.weights α) (t.column u)⟩

theorem low (t : Instance) (u : Array F) (α : L) :
    LowDegree (t.test u α).n (t.test u α).table := degree (t.weights α) (t.column u)

theorem initial (t : Instance) (u : Array F) (fit : u.size ≤ t.Width) (α : L) :
    ¬QuadRound.Wrong (t.test u α) (QuadRound.beginAt (t.test u α)) (t.test u α).n ↔
      t.batch α u = 0 := by
  rw [QuadRound.Wrong,not_not,evaluates _ _ _ fit]
  change t.target α = cube (product (t.weights α) (t.column u)) (Radix16.variables t.profile) [] ↔ _
  rw [total,eq_comm]
  rfl

set_option exponentiation.threshold 512

theorem false_batch (t : Instance) (u : Array F) (fit : u.size ≤ t.Width) (wrong : ¬t.Holds u) :
    FractionLE (fun d : Digest64 => ∃ x, QuadDraw.draw? d = some x ∧
      t.dot (t.weights (model x)) u = t.target (model x)) (1893/2^280) := by
  have nz : t.poly u ≠ 0 := fun eq => wrong ((t.poly_zero u).mp eq)
  have sparse := QuadDraw.root_rate _ _ (t.poly_degree u) nz
  rw [Nat.cast_ofNat] at sparse
  apply sparse.mono_left
  rintro d ⟨x,read,eq⟩
  exact ⟨x,read,by rw [poly_eval];exact (t.evaluates _ _ fit).mpr eq⟩

end Instance
end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
