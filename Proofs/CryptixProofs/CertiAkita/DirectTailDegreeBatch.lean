import CryptixProofs.CertiAkita.DirectTailDegreeSum

/-!
# Separating the energy claim from the matrix batch

The linear residual has degree at most 1888. The coefficient of
degree 1889 is exactly the difference between the field sum of
squares and the declared energy. The same digest draw therefore
tests both identities. The result concerns field equality and
does not infer integer bounds on an arbitrary supplied column.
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

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

def residual (alpha : E) :=
  weighted h s ch u alpha - model (leading (bank alpha) h.prev.value h.prev.cm h.opening)

def defect : Polynomial L :=
  C (energy h u - model (scalar h.energy)) * X^1889

theorem residual_degree : Product.Poly 1888 (residual h s ch u) := by
  have terms : Product.Poly 1888 (weighted h s ch u) := by
    unfold weighted
    apply Product.Poly.total
    intro i
    let point := corner (Tail.variables h.a) i.val
    obtain ⟨f,d,e⟩ := evaluateWith_degree h s ch Product.variable_degree
      (Product.Path.constant point)
    refine ⟨f * C (cell u i.val),Polynomial.natDegree_mul_le.trans ?_,?_⟩
    · rw [Polynomial.natDegree_C,add_zero]
      exact d
    · intro a
      rw [Polynomial.eval_mul,Polynomial.eval_C,e]
  obtain ⟨f,df,ef⟩ := terms
  obtain ⟨g,dg,eg⟩ := leading_degree h Product.variable_degree
  refine ⟨f-g,(Polynomial.natDegree_sub_le ..).trans (max_le df dg),?_⟩
  intro a
  rw [Polynomial.eval_sub,ef,eg,residual]

theorem defect_coeff :
    (defect h u).coeff 1889 = energy h u - model (scalar h.energy) := by
  have at_degree (z : L) : (C z * X^1889).coeff 1889 = z := by simp
  exact at_degree _

theorem gap (alpha : E) :
    cube (table h s ch u alpha) (Tail.variables h.a) [] - model (target h alpha) =
      residual h s ch u alpha + (defect h u).eval (model alpha) := by
  rw [initial_sum,target_split,add_sub_add_comm,← mul_sub,residual,defect,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_comm]

private theorem small {f : Polynomial L} (degree : f.natDegree ≤ 1888) :
    (f + defect h u).natDegree ≤ 1889 :=
  (Polynomial.natDegree_add_le ..).trans (max_le (degree.trans (by decide))
    (Polynomial.natDegree_C_mul_X_pow_le _ _))

theorem extract {f : Polynomial L} (degree : f.natDegree ≤ 1888)
    (ev : ∀ a : E, f.eval (model a) = residual h s ch u a)
    (zero : f + defect h u = 0) : Holds h s ch u := by
  have coeff := congrArg (fun g : Polynomial L => g.coeff 1889) zero
  change (f + defect h u).coeff 1889 = (0 : Polynomial L).coeff 1889 at coeff
  rw [Polynomial.coeff_add,Polynomial.coeff_eq_zero_of_natDegree_lt
    (degree.trans_lt (by decide : 1888 < 1889)),zero_add,defect_coeff,Polynomial.coeff_zero]
    at coeff
  have vanish : f = 0 := by simpa only [defect,coeff,map_zero,zero_mul,add_zero] using zero
  refine ⟨fun a => sub_eq_zero.mp ?_,sub_eq_zero.mp coeff⟩
  change residual h s ch u a = 0
  rw [← ev,vanish,Polynomial.eval_zero]

theorem holds_iff :
    Holds h s ch u ↔ ∀ a : E,
      cube (table h s ch u a) (Tail.variables h.a) [] = model (target h a) := by
  constructor
  · rintro ⟨matrix,energyOK⟩ a
    rw [initial_sum,target_split,matrix a,energyOK]
  intro all
  obtain ⟨f,deg,ev⟩ := residual_degree h s ch u
  apply extract h s ch u deg ev
  have size : 1889 < Fintype.card E := by
    rw [Fintype.card_congr QuadField.equiv,QuadField.card]
    decide
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ QuadField.model_injective
    (fun a => ?_) ((small h u deg).trans_lt size)
  rw [Polynomial.eval_add,ev,← gap,all,sub_self]

theorem false_batch_le (n : ℕ) (room : 1889 ≤ n) (bad : ¬Holds h s ch u) :
    FractionLE (fun d : Digest64 => ∃ a, QuadDraw.draw? d = some a ∧
      ¬Wrong (goal h s ch u a) (beginAt (goal h s ch u a)) (Tail.variables h.a))
      ((n : ℝ)/2^280) := by
  obtain ⟨f,deg,ev⟩ := residual_degree h s ch u
  have ne : f + defect h u ≠ 0 := fun z => bad (extract h s ch u deg ev z)
  apply (QuadDraw.root_rate _ n ((small h u deg).trans room) ne).mono_left
  rintro d ⟨a,hit,ok⟩
  have good : model (target h a) = cube (table h s ch u a) (Tail.variables h.a) [] :=
    not_ne_iff.mp ok
  refine ⟨a,hit,?_⟩
  rw [Polynomial.eval_add,ev,← gap,good,sub_self]

theorem false_batch (bad : ¬Holds h s ch u) :
    FractionLE (fun d : Digest64 => ∃ a, QuadDraw.draw? d = some a ∧
      ¬Wrong (goal h s ch u a) (beginAt (goal h s ch u a)) (Tail.variables h.a))
      (1893/2^280) := by
  simpa only [Nat.cast_ofNat] using false_batch_le h s ch u 1893 (by decide) bad

end Cryptix.CertiAkita.Direct.Tail.Sum
