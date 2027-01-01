import CryptixProofs.CertiAkita.LinkCombined

/-!
# Public product table for the linked sumcheck

The weight at a cell has a fourfold lifted bit term and an ordered
power batch of 704 rank-one sign products. Contracting with any fixed
matrix gives the actual right-hand side of the uniform test.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiFRI.P3 (Fp5Model)
open LinkSign (K Signs claimed observed mix Bad Good Wrong)
open LinkLift (Diagonals Bounded table evalAt)


open LinkSign (sign)
open LinkLift (separated kernel)

variable {I J : Type}

def signWeight (draws : Signs I J) (w : K) (i : I) (j : J) : K :=
  ∑ k : Fin 704, w^(k.val+1) * (sign ((draws k).1 i) * sign ((draws k).2 j))

def publicWeight (A : I → Fp5Model) (B : J → Fp5Model) (draws : Signs I J)
    (r s w : K) (i : I) (j : J) : K :=
  4 * evalAt (kernel (A i) (B j)) r s + signWeight draws w i j

variable [Fintype I] [Fintype J]

theorem moment_sum (X : I → J → K) (A : I → Fp5Model) (B : J → Fp5Model) (r s : K) :
    (∑ i, ∑ j, X i j * (4 * evalAt (kernel (A i) (B j)) r s)) =
      4 * separated X A B r s := by
  rw [← LinkLift.table_eval,LinkLift.eval,table,LinkLift.eval_D_at]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [LinkLift.lifted_cast]
  ring

private theorem rotate (f : I → J → Fin 704 → K) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sign_sum (X : I → J → K) (draws : Signs I J) (w : K) :
    (∑ i, ∑ j, X i j * signWeight draws w i j) =
      ∑ k : Fin 704, w^(k.val+1) * observed X draws k := by
  simp only [signWeight,Finset.mul_sum,observed,LinkSign.probe]
  rw [rotate]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

theorem public_sum (X : I → J → K) (A : I → Fp5Model) (B : J → Fp5Model)
    (draws : Signs I J) (r s w : K) :
    (∑ i, ∑ j, X i j * publicWeight A B draws r s w i j) =
      mix (4 * separated X A B r s) (observed X draws) w := by
  simp only [publicWeight,mul_add,Finset.sum_add_distrib,moment_sum,sign_sum,mix]

end Cryptix.CertiAkita.LinkCombined
