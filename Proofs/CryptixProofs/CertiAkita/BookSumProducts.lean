import Cryptix.CertiAkita.BookSumStage1
import CryptixProofs.CertiAkita.BookSumRange

/-!
# Range-tree products and interstage batching

A lane consumes consecutive blocks of exactly `arity` children.
The next stage uses the entire new child vector in the original
order and restarts its geometric weights at exponent zero.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F q)
open Fp128.Ext (scalar)


def geometric (gamma : K) (n : ℕ) : List K :=
  (List.range n).map (fun i => gamma ^ i)

theorem powers_scalar_aux (gamma : F) (n : ℕ) (w : F) :
    (powers gamma n w).map scalar =
      (List.range n).map (fun i => scalar w * scalar gamma ^ i) := by
  induction n generalizing w with
  | zero => simp [powers]
  | succ n ih =>
    rw [powers,List.map_cons,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [pow_zero,mul_one,Function.comp_def,pow_succ',scalar_mul,mul_assoc]

theorem powers_scalar (gamma : F) (n : ℕ) :
    (powers gamma n 1).map scalar = geometric (scalar gamma) n := by
  rw [powers_scalar_aux]
  simp only [geometric,scalar_one,one_mul]

theorem powers_length (gamma : F) (n : ℕ) (w : F) :
    (powers gamma n w).length = n := by
  have h := congrArg List.length (powers_scalar_aux gamma n w)
  simpa only [List.length_map,List.length_range] using h

def batch (ws xs : List K) : K := (List.zipWith (· * ·) ws xs).sum

theorem batch_eval_aux (gamma : F) (xs : List F) (w : F) :
    batch ((powers gamma xs.length w).map scalar) (xs.map scalar) =
      scalar w * scalar (eval gamma xs) := by
  induction xs generalizing w with
  | nil => simp [batch,eval,scalar_zero]
  | cons x xs ih =>
    rw [List.length_cons,powers,List.map_cons,List.map_cons]
    change scalar w * scalar x +
        batch ((powers gamma xs.length (w*gamma)).map scalar) (xs.map scalar) = _
    rw [ih,eval,scalar_add,scalar_mul,scalar_mul,mul_add,mul_assoc]

theorem batch_eval (gamma : F) (xs : List F) :
    scalar (eval gamma xs) = batch (geometric (scalar gamma) xs.length) (xs.map scalar) := by
  rw [← powers_scalar,batch_eval_aux,scalar_one,one_mul]

theorem mul_fold (xs : List F) (seed : F) :
    scalar (xs.foldl (· * ·) seed) = scalar seed * (xs.map scalar).prod := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,scalar_mul,List.map_cons,List.prod_cons,mul_assoc]

def blockSum (a : ℕ) : List K → List K → K
  | [], _ => 0
  | w :: ws, xs => w * (xs.take a).prod + blockSum a ws (xs.drop a)

theorem products_scalar (a : ℕ) (ws xs : List F) :
    scalar (products a ws xs) = blockSum a (ws.map scalar) (xs.map scalar) := by
  induction ws generalizing xs with
  | nil => simp [products,blockSum,scalar_zero]
  | cons w ws ih =>
    rw [products,scalar_add,scalar_mul,mul_fold,scalar_one,one_mul,ih,List.map_cons,
      blockSum,List.map_take,List.map_drop]

variable {n a : ℕ} {st out : State} {p : Product}

/-- A successful transition fixes the outgoing claim and all the
weights, in addition to checking the product sumcheck itself. -/
def ProductStep (n a : ℕ) (st : State) (p : Product) (out : State) : Prop :=
  p.children.size = a * st.weights.length ∧
  (∃ last, Accepted n a st.claim (some st.tau) p.pass.bodies p.pass.challenges last ∧
    scalar last = blockSum a (st.weights.map scalar) (p.children.toList.map scalar)) ∧
  out.tau = p.pass.challenges ∧
  scalar out.claim = batch (geometric (scalar p.gamma) p.children.size)
    (p.children.toList.map scalar) ∧
  out.weights.map scalar = geometric (scalar p.gamma) p.children.size

theorem advance_iff :
    advance? n a st p = some out ↔ ProductStep n a st p out := by
  constructor
  · unfold advance?
    split
    · rename_i valid
      intro eq
      obtain rfl := Option.some.inj eq
      refine ⟨valid.1,⟨_,verify_iff.mp valid.2,products_scalar ..⟩,rfl,?_,powers_scalar ..⟩
      change scalar (eval p.gamma p.children.toList) = _
      rw [batch_eval,Array.length_toList]
    · simp
  · rintro ⟨count,⟨last,h,check⟩,tau,claim,weights⟩
    have ok := (h.scalar_check (products a st.weights p.children.toList)).mpr
      (check.trans (products_scalar ..).symm)
    have good : out.claim = eval p.gamma p.children.toList := by
      apply scalar_injective
      rw [batch_eval,Array.length_toList]
      exact claim
    have ws : out.weights = powers p.gamma p.children.size 1 := by
      apply List.map_injective_iff.mpr scalar_injective
      exact weights.trans (powers_scalar ..).symm
    rw [advance?,ite_eq_left (And.intro count ok),← tau,← good,← ws]

theorem ProductStep.shape (h : ProductStep n a st p out) :
    st.tau.size = n ∧ out.tau.size = n ∧ out.weights.length = a * st.weights.length := by
  obtain ⟨count,⟨_,ok,_⟩,tau,_,ws⟩ := h
  have fit : 0 < n ∧ st.tau.size = n := ok.1.2
  have len := congrArg List.length ws
  simp only [geometric,List.length_map,List.length_range] at len
  exact ⟨fit.2,(congrArg Array.size tau).trans ok.2.2.1,len.trans count⟩

end Cryptix.CertiAkita.BookSum
