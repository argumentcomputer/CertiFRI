import CryptixProofs.CertiAkita.QuadSuccessorSumGates

/-!
# Honest restricted polynomials

The initial cube sum is the batch of the five multilinear claims.
The degree is at most nine for the paired range polynomial and
three for the Boolean product check, including equality weights.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F K L E scalar model)
open QuadRoot (Profile Row Packet)
open Nibble (Table value)
open QuadCube (basis cube)
open Polynomial (C X)
open scoped Classical

variable {n : ℕ}

def input (p : Phase) (a : Profile) (u : Array F) : Table (dimension a) :=
  match p with
  | .range => squares a u
  | .square => lanes a u

def body (s : Stage) (t : Table n) (b : E) (xs : List L) : L :=
  chi (s.target.map model) xs *
    combine (model b) (fun j => gate s.phase j (value t j xs))

theorem initial (s : Stage) (t : Table n) (b : E) (size : s.target.length = n) :
    cube (body s t b) n [] =
      combine (model b) (fun j => value (applyTable s.phase t) j (s.target.map model)) := by
  rw [enumerate]
  have len : (s.target.map model).length = n := by rw [List.length_map,size]
  simp only [body,chi_bits _ _ _ len,combine,at_bits,← map_gate,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold value
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold applyTable
  ac_rfl

theorem gate_degree (p : Phase) (j : Fin 5) (f : Polynomial L) (hf : f.natDegree ≤ 1) :
    (gate p j f).natDegree ≤ p.degree-1 := by
  cases p with
  | square =>
    rw [gate]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf
      ((Polynomial.natDegree_add_le _ _).trans (max_le hf (by simp : (1:Polynomial L).natDegree ≤ 1))))
  | range =>
    rw [gate]
    split
    · exact hf.trans (by decide)
    · unfold q8
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum (g:=fun _ => 1) (fun i _ => ?_)).trans (by simp [Phase.degree])
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le hf
      have e : ((i.val : Polynomial L) * (i.val+1)) =
          C ((i.val : L) * (i.val+1)) := by simp
      rw [e,Polynomial.natDegree_C]
      decide

theorem chi_degree (ts xs ys : List L) :
    ∃ q : Polynomial L, q.natDegree ≤ 1 ∧ ∀ r, q.eval r = chi ts (xs ++ [r] ++ ys) := by
  induction xs generalizing ts with
  | nil =>
    cases ts with
    | nil => exact ⟨1,by simp,by simp [chi]⟩
    | cons t ts =>
      refine ⟨(C t * X + (1-C t)*(1-X)) * C (chi ts ys),?_,?_⟩
      · compute_degree!
      · intro r
        simp [chi]
  | cons x xs ih =>
    cases ts with
    | nil => exact ⟨1,by simp,by simp [chi]⟩
    | cons t ts =>
      obtain ⟨q,hq,eq⟩ := ih ts
      exact ⟨C (t*x+(1-t)*(1-x))*q,(Polynomial.natDegree_C_mul_le _ _).trans hq,
        by intro r;simp only [Polynomial.eval_mul,Polynomial.eval_C,eq,List.cons_append,chi]⟩

theorem body_degree (s : Stage) (t : Table n) (b : E) (xs ys : List L) :
    ∃ q : Polynomial L, q.natDegree ≤ s.phase.degree ∧
      ∀ r, q.eval r = body s t b (xs ++ [r] ++ ys) := by
  obtain ⟨w,hw,eq⟩ := chi_degree (s.target.map model) xs ys
  let part := fun j => gate s.phase j (Nibble.affine t j xs ys)
  refine ⟨w * ∑ j : Fin 5, C (model b ^ j.val) * part j,?_,?_⟩
  · apply Polynomial.natDegree_mul_le.trans
    have degree : 1+(s.phase.degree-1) ≤ s.phase.degree := by cases s.phase <;> decide
    refine le_trans (Nat.add_le_add hw ?_) degree
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (gate_degree s.phase i _ (Nibble.degree ..))
  · intro r
    have term (j : Fin 5) : (part j).eval r = gate s.phase j (value t j (xs ++ [r] ++ ys)) := by
      rw [← Nibble.eval_affine]
      exact map_gate (Polynomial.evalRingHom r) _ _ _
    simp only [body,combine,Polynomial.eval_mul,eq,Polynomial.eval_finsetSum,
      Polynomial.eval_C,term]

theorem round_degree (s : Stage) (t : Table n) (b : E) (xs : List L) (k : ℕ) (ys : List L) :
    ∃ q : Polynomial L, q.natDegree ≤ s.phase.degree ∧
      ∀ r, q.eval r = cube (body s t b) k (xs ++ [r] ++ ys) := by
  induction k generalizing ys with
  | zero => exact body_degree s t b xs ys
  | succ k ih =>
    obtain ⟨u,hu,eu⟩ := ih (ys ++ [0])
    obtain ⟨v,hv,ev⟩ := ih (ys ++ [1])
    refine ⟨u+v,(Polynomial.natDegree_add_le _ _).trans (max_le hu hv),?_⟩
    intro r
    rw [Polynomial.eval_add,eu,ev,cube]
    simp only [List.append_assoc]

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
