import CryptixProofs.CertiAkita.DirectTraceLayout

/-!
# The conjugate evaluation line over p275²

Restricting all remaining coordinates and the selector to one affine
line yields degree at most the number of remaining bits plus one.
The linear coefficient is recovered without transmitting it, including
when both endpoint coordinates coincide.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.TraceLine

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F half embed u)
open Reduction (Pending)

open QuadField (K L model)
open QuadCube (basis)
open Polynomial (C X)

def line (x y : E) : Polynomial L :=
  C (model x) + X * C (model y-model x)

theorem line_eval (x y t : E) : (line x y).eval (model t) = model (affine x y t) := by
  simp [line,affine,mul_comm]

theorem line_degree (x y : E) : (line x y).natDegree ≤ 1 := by
  unfold line
  compute_degree!

def chi : List E → Nat → Polynomial L
  | [],_ => 1
  | x::xs,i =>
    (if i.testBit 0 then line x x.conj else 1-line x x.conj) * chi xs (i/2)

theorem chi_eval (xs : List E) (i : Nat) (t : E) :
    (chi xs i).eval (model t) =
      basis ((xs.map fun x => affine x x.conj t).map model) i := by
  induction xs generalizing i with
  | nil => simp [chi,basis]
  | cons x xs ih =>
    simp only [chi,List.map_cons,QuadCube.basis_cons,Polynomial.eval_mul,ih]
    split <;> simp only [line_eval,Polynomial.eval_sub,Polynomial.eval_one]

theorem chi_degree (xs : List E) (i : Nat) : (chi xs i).natDegree ≤ xs.length := by
  induction xs generalizing i with
  | nil => simp [chi]
  | cons x xs ih =>
    rw [chi,List.length_cons,add_comm]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ (ih (i/2)))
    split
    · exact line_degree ..
    · exact (Polynomial.natDegree_sub_le ..).trans (max_le (by simp) (line_degree ..))

def selectorPoly (w : Selector × Selector) (z : E × E) :=
  line w.1.low w.2.low * C (model z.1) + line w.1.high w.2.high * C (model z.2)

theorem selector_degree (w : Selector × Selector) (z : E × E) :
    (selectorPoly w z).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_) <;>
    refine Polynomial.natDegree_mul_le.trans ?_ <;>
    rw [Polynomial.natDegree_C,add_zero] <;> exact line_degree ..

def honest (r : Split) (v : Array F) :=
  ∑ i : Fin (2^r.rest.length),
    chi r.rest i.val * selectorPoly (weights r.x r.y) (slots v i.val)

theorem honest_degree (r : Split) (v : Array F) :
    (honest r v).natDegree ≤ r.rest.length+1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (chi_degree ..) (selector_degree ..))

theorem honest_eval (r : Split) (v : Array F) (t : E) :
    (honest r v).eval (model t) =
      packed v (r.z t) (mix (weights r.x r.y) t) := by
  have eq : 2^r.rest.length = 2^(r.z t).length := by rw [Split.z,List.length_map]
  unfold honest packed
  rw [← Equiv.sum_comp (finCongr eq) (fun i => basis ((r.z t).map model) i.val *
    pair (mix (weights r.x r.y) t) (slots v i.val))]
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,selectorPoly,Polynomial.eval_add,
    Polynomial.eval_C,chi_eval,line_eval,pair,mix,Split.z]
  rfl

theorem affine_zero (x y : E) : affine x y 0 = x := by
  apply QuadField.model_injective
  simp [affine]

theorem affine_one (x y : E) : affine x y 1 = y := by
  apply QuadField.model_injective
  simp [affine]

theorem endpoints (r : Split) (h : r.lo.length = 8) (v : Array F) :
    (honest r v).eval 0 + star ((honest r v).eval 1) = flat v r.whole := by
  have zero := honest_eval r v 0
  have one := honest_eval r v 1
  have z : r.z 0 = r.rest := by simp [Split.z,affine_zero]
  have o : r.z 1 = r.rest.map E.conj := by simp [Split.z,affine_one]
  have left (w : Selector × Selector) : mix w 0 = w.1 := by simp [mix,affine_zero]
  have right (w : Selector × Selector) : mix w 1 = w.2 := by simp [mix,affine_one]
  rw [QuadField.model_zero,z,left] at zero
  rw [QuadField.model_one,o,right] at one
  rw [zero,one,two_endpoints r h]

def tailPoly : List E → Polynomial L
  | [] => 0
  | x::xs => C (model x) + X * tailPoly xs

theorem tail_eval (xs : List E) (t : E) :
    (tailPoly xs).eval (model t) = model (Reduction.horner t xs) := by
  induction xs with
  | nil => simp [tailPoly,Reduction.horner]
  | cons x xs ih => simp [tailPoly,Reduction.horner,ih]

theorem tail_degree (xs : List E) : (tailPoly xs).natDegree ≤ xs.length-1 := by
  induction xs with
  | nil => simp [tailPoly]
  | cons a xs ih =>
    cases xs with
    | nil => simp [tailPoly]
    | cons x l =>
      rw [tailPoly]
      refine (Polynomial.natDegree_add_le ..).trans
        (max_le (by simp) (Polynomial.natDegree_mul_le.trans ?_))
      rw [Polynomial.natDegree_X]
      simp only [List.length_cons] at *
      omega

def sent (m : Message) (v : E) :=
  C (model m.c₀) + X * (C (model ((v-m.c₀).conj - m.c₀ - Reduction.horner 1 m.high)) +
    X * tailPoly m.high)

theorem sent_eval (m : Message) (v t : E) :
    (sent m v).eval (model t) = model (m.eval v t) := by
  simp only [sent,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Message.eval,QuadField.model_add,QuadField.model_mul,tail_eval]

theorem sent_degree (m : Message) (v : E) :
    (sent m v).natDegree ≤ m.high.length+1 := by
  have bound := tail_degree m.high
  unfold sent
  cases eq : m.high with
  | nil =>
    simp only [tailPoly,mul_zero,add_zero]
    compute_degree!
  | cons x xs =>
    rw [eq] at bound
    refine (Polynomial.natDegree_add_le ..).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans ?_))
    rw [Polynomial.natDegree_X,add_comm 1]
    refine Nat.add_le_add_right ((Polynomial.natDegree_add_le ..).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans ?_))) _
    rw [Polynomial.natDegree_X]
    simp only [List.length_cons] at bound ⊢
    omega

theorem sent_endpoints (m : Message) (v : E) :
    (sent m v).eval 0 + star ((sent m v).eval 1) = model v := by
  have h := tail_eval m.high 1
  rw [QuadField.model_one] at h
  simp only [sent,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h,
    QuadField.model_sub,QuadField.model_conj,one_mul,zero_mul,add_zero]
  rw [show model m.c₀ + (star (model v - model m.c₀) - model m.c₀ -
    model (Reduction.horner 1 m.high) + model (Reduction.horner 1 m.high)) =
    star (model v - model m.c₀) by ring,star_star,add_sub_cancel]

end Cryptix.CertiAkita.Direct.TraceLine
