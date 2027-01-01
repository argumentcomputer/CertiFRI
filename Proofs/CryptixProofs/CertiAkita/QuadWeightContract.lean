import CryptixProofs.CertiAkita.QuadWeightSpec

/-!
# Matrix identity for the two quadratic marginals

Interchange the component and matrix sums, then separate each
rank-one product. The component multiplier is three for a quintic
wrap. The sign part has no constant term.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadWeight

open Cryptix.CertiFRI.P3 (Fp5Model)
open QuadField (L model)
open QuadCube (Index)
open LinkLift (factor slot left right)

variable {I J : Type} [Fintype I] [Fintype J]

private theorem rotate {T : Type} [Fintype T] (f : I → J → T → L) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem rank_one (u f : I → L) (v g : J → L) :
    (∑ i, ∑ j, u i * v j * (f i * g j)) =
      (∑ i, u i * f i) * ∑ j, v j * g j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ac_rfl

private theorem arrange (x c y p : L) :
    x * (c * y * p) = c * (x * y) * p := by
  rw [← mul_assoc,mul_left_comm x c y]

attribute [local irreducible] LinkLift.left LinkLift.factor LinkLift.slot
  LinkLift.kernel LinkLift.evalAt sign

private theorem right_linear (v : J → L) (B : J → Fp5Model) (r s : L) (a : Fin 5) :
    (∑ j, v j * right (B j) r s a) =
      ∑ b, (factor a b : L) * linear v B r b * s^(slot a b).val := by
  simp only [right,linear,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => arrange ..

theorem moments (u : I → L) (v : J → L) (A : I → Fp5Model) (B : J → Fp5Model) (r s : L) :
    (∑ i, ∑ j, u i * v j * LinkLift.evalAt (LinkLift.kernel (A i) (B j)) r s) =
      ∑ a, ∑ b, (factor a b : L) *
        (linear u A r a * linear v B r b) * s^(slot a b).val := by
  simp only [LinkLift.eval_kernel,Finset.mul_sum]
  rw [rotate]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rank_one u (fun i => left (A i) r a) v (fun j => right (B j) r s a),right_linear]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact arrange (linear u A r a) (factor a b) (linear v B r b) (s^(slot a b).val)

theorem probes (u : I → L) (v : J → L) (d : I → Fin 704 → Bool) (e : J → Fin 704 → Bool)
    (w : L) :
    (∑ i, ∑ j, u i * v j *
      (∑ k : Fin 704, w^(k.val+1) * (sign (d i k) * sign (e j k)))) =
      ∑ k : Fin 704, w^(k.val+1) * (signAxis u d k * signAxis v e k) := by
  simp only [Finset.mul_sum]
  rw [rotate]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [signAxis,signAxis,← rank_one u (fun i => sign (d i k)) v (fun j => sign (e j k))]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem contract_eq (H : QuadWire.Channel) (h : QuadWire.Header) (a : LinkAxis.Axes)
    (u v : Index h.nv → L) :
    contract u v (view h.nv a.a) (view h.nv a.b)
      (fun i => flag H h.seed 0 i.val) (fun j => flag H h.seed 1 j.val)
      (model h.r) (model h.s) (model h.w) =
    ∑ i, ∑ j, u i * v j * kernel H h a i j := by
  rw [contract,← moments,← probes]
  simp only [kernel,mul_add,Finset.sum_add_distrib]
  apply congrArg (· + _)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end Cryptix.CertiAkita.QuadWeight
