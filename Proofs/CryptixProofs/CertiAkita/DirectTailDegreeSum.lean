import Cryptix.CertiAkita.DirectTailReader
import CryptixProofs.CertiAkita.DirectTailDegree
import CryptixProofs.CertiAkita.DirectProductProblem

/-!
# The sum-check polynomial of the direct packed tail

Both terms use the same multilinear extension of the same
zero-extended column. On the Boolean cube this gives the sum of
its public linear projection and its sum of squares weighted by
the energy challenge. Every coordinate has degree at most two.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sum

open QuadField (E F K L model)
open QuadCube (cube LowDegree)
open QuadRound (Wrong beginAt)
open QuadSuccessor.Radix16
open Reduction.Projection (scalar)
open Product (bank leading cell corner real)
open Polynomial (C X)

variable (h : Header) (s : Array F) (ch : ℕ → QuadShell.Challenge) (u : Array F)

def column : Fusion.Column (Tail.variables h.a) := fun i => cell u i.val

def table (alpha : E) (xs : List L) : L :=
  let z := Fusion.eval (column h u) xs
  (model (evaluateWith h s ch alpha (real xs)) + model (beta alpha) * z) * z

def goal (alpha : E) : QuadRound.Target :=
  ⟨Tail.variables h.a,target h alpha,table h s ch u alpha⟩

def weighted (alpha : E) : L :=
  ∑ i : Fin (2^Tail.variables h.a),
    model (evaluateWith h s ch alpha (corner (Tail.variables h.a) i.val)) * cell u i.val

def energy : L := ∑ i : Fin (2^Tail.variables h.a), cell u i.val ^ 2

def MatrixHolds : Prop :=
  ∀ a, weighted h s ch u a = model (leading (bank a) h.prev.value h.prev.cm h.opening)

def EnergyHolds : Prop := energy h u = model (scalar h.energy)

def Holds : Prop := MatrixHolds h s ch u ∧ EnergyHolds h u

theorem beta_model (alpha : E) : model (beta alpha) = model alpha ^ 1889 :=
  Product.power_at alpha (by decide : 1889 < 1890)

theorem initial_sum (alpha : E) :
    cube (table h s ch u alpha) (Tail.variables h.a) [] =
      weighted h s ch u alpha + model alpha ^ 1889 * energy h u := by
  rw [RangeSum.enumerate]
  simp only [table,Fusion.eval_bits,column,weighted,corner,energy,beta_model,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum,sq]

theorem restrict_weight (alpha : E) (xs ys : List L) :
    ∃ f : Polynomial L, f.natDegree ≤ 1 ∧
      ∀ r : L, f.eval r = model (evaluateWith h s ch alpha (real (xs ++ [r] ++ ys))) := by
  obtain ⟨f,deg,ev⟩ := evaluateWith_degree h s ch (Product.fixed 0 alpha)
    (Product.Path.line (real xs) (real ys))
  refine ⟨f,deg,fun r => ?_⟩
  obtain ⟨x,rfl⟩ := QuadField.model_surjective r
  have eq : real (xs ++ [model x] ++ ys) = real xs ++ [x] ++ real ys := by
    simp only [real,List.map_append,List.map_cons,List.map_nil]
    rw [show QuadField.equiv.symm (model x) = x from QuadField.equiv.symm_apply_apply x]
  rw [eq]
  exact ev x

theorem restrict_total (alpha : E) (xs : List L) (k : ℕ) (ys : List L) :
    ∃ f : Polynomial L, f.natDegree ≤ 2 ∧
      ∀ r : L, f.eval r = cube (table h s ch u alpha) k (xs ++ [r] ++ ys) := by
  induction k generalizing ys with
  | zero =>
    obtain ⟨f,hf,ef⟩ := restrict_weight h s ch alpha xs ys
    obtain ⟨g,hg,eg⟩ := Fusion.restriction (column h u) xs ys
    have small : (C (model (beta alpha))*g).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,zero_add]; exact hg)
    have add := (Polynomial.natDegree_add_le ..).trans (max_le hf small)
    refine ⟨(f+C (model (beta alpha))*g)*g,Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add add hg),?_⟩
    intro r
    rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      ef,eg,cube,table]
  | succ k ih =>
    obtain ⟨f,hf,ef⟩ := ih (ys ++ [0])
    obtain ⟨g,hg,eg⟩ := ih (ys ++ [1])
    refine ⟨f+g,(Polynomial.natDegree_add_le _ _).trans (max_le hf hg),?_⟩
    intro r
    rw [Polynomial.eval_add,ef,eg,cube]
    simp only [List.append_assoc]

theorem low (alpha : E) :
    LowDegree (goal h s ch u alpha).n (goal h s ch u alpha).table := by
  intro xs k _
  simpa only [goal,List.append_nil] using restrict_total h s ch u alpha xs k []

theorem endpoint (alpha : E) (xs : List E) (y claim : E)
    (eq : model y = Fusion.eval (column h u) (xs.map model))
    (ok : finalCheck (evaluateWith h s ch alpha xs) (beta alpha) y claim = true) :
    model claim = table h s ch u alpha (xs.map model) := by
  rw [finalCheck,decide_eq_true_eq] at ok
  rw [← ok,QuadField.model_mul,QuadField.model_add,QuadField.model_mul,eq,table,Product.model_real]

end Cryptix.CertiAkita.Direct.Tail.Sum
