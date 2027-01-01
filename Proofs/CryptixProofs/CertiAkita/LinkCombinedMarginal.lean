import CryptixProofs.CertiAkita.LinkCombinedWeight

/-!
# Low and high marginal contraction

At an opening point the Boolean-table weights factor into one
low-axis vector and one high-axis vector. Applying the sum identity
to their rank-one product recovers the public multilinear extension.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiFRI.P3 (Fp5Model)
open LinkSign (K Signs claimed observed mix Bad Good Wrong)
open LinkLift (Diagonals Bounded table evalAt)


open LinkLift (left right factor slot separated)

variable {I J : Type} [Fintype I] [Fintype J]

def linear (z : I → K) (A : I → Fp5Model) (r : K) (a : Fin 5) : K :=
  ∑ i, z i * left (A i) r a

def signAxis (z : I → K) (d : Fin 704 → I → Bool) (k : Fin 704) : K :=
  ∑ i, z i * LinkSign.sign (d k i)

def contract (u : I → K) (v : J → K) (A : I → Fp5Model) (B : J → Fp5Model)
    (draws : Signs I J) (r s w : K) : K :=
  4 * (∑ a, ∑ b, (factor a b : K) * linear u A r a * linear v B r b * s^(slot a b).val) +
    ∑ k : Fin 704, w^(k.val+1) *
      (signAxis u (fun k => (draws k).1) k * signAxis v (fun k => (draws k).2) k)

theorem rank_one (u f : I → K) (v g : J → K) :
    (∑ i, ∑ j, u i * v j * f i * g j) =
      (∑ i, u i * f i) * ∑ j, v j * g j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem rank_one_probe (u : I → K) (v : J → K) (draws : Signs I J) (k : Fin 704) :
    observed (fun i j => u i * v j) draws k =
      signAxis u (fun k => (draws k).1) k * signAxis v (fun k => (draws k).2) k :=
  rank_one u (fun i => LinkSign.sign ((draws k).1 i))
    v (fun j => LinkSign.sign ((draws k).2 j))

theorem right_linear (v : J → K) (B : J → Fp5Model) (r s : K) (a : Fin 5) :
    (∑ j, v j * right (B j) r s a) =
      ∑ b, (factor a b : K) * linear v B r b * s^(slot a b).val := by
  simp only [right,linear,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem rank_one_moment (u : I → K) (v : J → K) (A : I → Fp5Model) (B : J → Fp5Model)
    (r s : K) :
    separated (fun i j => u i * v j) A B r s =
      ∑ a, ∑ b, (factor a b : K) * linear u A r a * linear v B r b * s^(slot a b).val := by
  unfold separated
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rank_one u (fun i => left (A i) r a) v (fun j => right (B j) r s a),
    right_linear,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [linear]
  ring

theorem contract_eq (u : I → K) (v : J → K) (A : I → Fp5Model) (B : J → Fp5Model)
    (draws : Signs I J) (r s w : K) :
    contract u v A B draws r s w =
      ∑ i, ∑ j, u i * v j * publicWeight A B draws r s w i j := by
  rw [public_sum (fun i j => u i * v j),rank_one_moment]
  simp only [contract,mix,rank_one_probe]

end Cryptix.CertiAkita.LinkCombined
