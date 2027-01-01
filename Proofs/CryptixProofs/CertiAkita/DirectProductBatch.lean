import CryptixProofs.CertiAkita.DirectProductProblem

/-!
# Soundness of the 1,894-power batch in the direct product verifier

The five high coefficients of the discrepancy polynomial are exactly
the five range errors. Removing those coefficients leaves the matrix
identity for every batching scalar. The two conclusions are simultaneous.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

variable {κ : Type} [ShellTape κ]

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

def errorPoly (f : Fin 5 → L) : Polynomial L :=
  ∑ j, C (f j) * X^(1889+j.val)

theorem error_eval (f : Fin 5 → L) (x : E) :
    (errorPoly f).eval (model x) = mix x f := by
  simp only [errorPoly,mix,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,mul_comm]

theorem error_coeff (f : Fin 5 → L) (i : Fin 5) :
    (errorPoly f).coeff (1889+i.val) = f i := by
  simp [errorPoly,Fin.val_inj]

theorem error_degree (f : Fin 5 → L) : (errorPoly f).natDegree ≤ 1893 := by
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

namespace Instance

variable (p : Instance) (u : Array F)

def residual (a : E) := weighted p.layout u (p.matrix a) - model (p.target a)

theorem residual_degree : Poly 1888 (p.residual u) := by
  have terms : Poly 1888 (fun x => weighted p.layout u (p.matrix x)) := by
    unfold weighted
    apply Poly.total
    intro i
    let xs := corner (p.layout.n+2) i.val
    obtain ⟨f,d,e⟩ := p.matrix_degree variable_degree (.constant xs)
    refine ⟨f*C (cell u i.val),Polynomial.natDegree_mul_le.trans ?_,?_⟩
    · rw [Polynomial.natDegree_C,add_zero]
      exact d
    · intro t
      simp only [Polynomial.eval_mul,Polynomial.eval_C,e,xs]
  obtain ⟨f,df,ef⟩ := terms
  obtain ⟨g,dg,eg⟩ := p.target_degree
  refine ⟨f-g,(Polynomial.natDegree_sub_le ..).trans (max_le df dg),?_⟩
  intro x
  simp only [residual,Polynomial.eval_sub,ef,eg]

def delta (j : Fin 5) := model (p.claims.values j) - readout p.layout u p.claims j

theorem gap (size : u.size = p.layout.active) (len : p.claims.point.length = p.layout.n)
    (a : E) :
    cube (p.table u a) (p.layout.n+2) [] - model (p.initial a) =
    p.residual u a + (errorPoly (p.delta u)).eval (model a) := by
  rw [initial_sum,target_split,QuadField.model_sub,reported_eq,error_eval]
  have eq : p.publicWeight a =
      fun xs => p.matrix a xs - checkWeight (bank a) p.claims xs p.layout.rows :=
    funext (p.weight_split a)
  rw [eq,weighted_sub,upper_eq _ _ size _ len,residual]
  simp only [mix,delta,mul_sub,Finset.sum_sub_distrib]
  ring

theorem extract {f : Polynomial L} (small : f.natDegree ≤ 1888)
    (eval : ∀ a : E, f.eval (model a) = p.residual u a)
    (zero : f + errorPoly (p.delta u) = 0) : p.Holds u := by
  have eq (j : Fin 5) : p.delta u j = 0 := by
    have h := congrArg (fun g : Polynomial L => g.coeff (1889+j.val)) zero
    change (f + errorPoly (p.delta u)).coeff (1889+j.val) = _ at h
    rw [Polynomial.coeff_add,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
      f.natDegree < 1889+j.val),zero_add,error_coeff] at h
    exact h
  have mz : f = 0 := by simpa [errorPoly,eq] using zero
  refine ⟨fun a => sub_eq_zero.mp ?_,fun j => sub_eq_zero.mp (eq j)⟩
  change p.residual u a = 0
  rw [← eval,mz,Polynomial.eval_zero]

set_option exponentiation.threshold 512

theorem false_batch (size : u.size = p.layout.active)
    (len : p.claims.point.length = p.layout.n) (bad : ¬p.Holds u) :
    FractionLE (fun d : Digest64 => ∃ x, QuadDraw.draw? d = some x ∧
      ¬Wrong (p.goal u x) (beginAt (p.goal u x)) (p.layout.n+2)) (1893/2^280) := by
  obtain ⟨f,small,ev⟩ := p.residual_degree u
  have ne : f + errorPoly (p.delta u) ≠ 0 := fun h => bad (p.extract u small ev h)
  have degree : (f + errorPoly (p.delta u)).natDegree ≤ 1893 :=
    (Polynomial.natDegree_add_le ..).trans
      (max_le (small.trans (by decide)) (error_degree _))
  have bound := QuadDraw.root_rate _ 1893 degree ne
  rw [Nat.cast_ofNat] at bound
  apply bound.mono_left
  rintro d ⟨a,hit,yes⟩
  have ok : model (p.initial a) = cube (p.table u a) (p.layout.n+2) [] := not_ne_iff.mp yes
  refine ⟨a,hit,?_⟩
  rw [Polynomial.eval_add,ev,← gap p u size len,ok,sub_self]

end Instance
end Cryptix.CertiAkita.Direct.Product
