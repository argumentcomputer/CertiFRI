import CryptixProofs.CertiAkita.LinkLiftData

/-!
# Evaluating the integer diagonals at two field points

The bit convolution factors at any point. For the component variable
the factor of three stays on the right side of each of five separable
terms. The fp128 challenge is unrestricted.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkLift

open Cryptix.CertiFRI.P3

variable {R : Type*} [CommRing R]

private theorem rotate {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (f : U → V → W → R) :
    (∑ u, ∑ v, ∑ w, f u v w) = ∑ w, ∑ u, ∑ v, f u v w := by
  calc
    _ = ∑ u, ∑ w, ∑ v, f u v w := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem evalAt_sum {T : Type*} [Fintype T] (f : T → Diagonals) (r s : R) :
    evalAt (fun k t => ∑ i, f i k t) r s = ∑ i, evalAt (f i) r s := by
  simp only [evalAt,Int.cast_sum,Finset.sum_mul]
  exact rotate (fun k t i => (f i k t : R) * r^t.val * s^k.val)

theorem evalAt_scale (z : ℤ) (d : Diagonals) (r s : R) :
    evalAt (fun k t => z * d k t) r s = (z : R) * evalAt d r s := by
  simp only [evalAt,Int.cast_mul,Finset.mul_sum,mul_assoc]

theorem eval_convolution (x y : Fp5Model) (a b : Fin 5) (r : R) :
    (∑ t : Fin 127, (convolution x y a b t : R) * r^t.val) =
      left x r a * left y r b := by
  simp only [convolution,Int.cast_sum,Finset.sum_mul]
  rw [← rotate (fun (u v : Fin 64) (t : Fin 127) =>
    ((if degree u v = t then digit x a u * digit y b v else 0 : ℤ) : R) * r^t.val)]
  rw [left,left,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single_of_mem (degree u v) (Finset.mem_univ _)]
  · rw [ite_eq_left (show degree u v = degree u v from rfl),Int.cast_mul]
    simp only [degree,pow_add]
    ring
  · intro t _ ne
    simp [Ne.symm ne]

theorem eval_block (x y : Fp5Model) (a b : Fin 5) (r s : R) :
    evalAt (block x y a b) r s =
      (factor a b : R) * (left x r a * left y r b) * s^(slot a b).val := by
  rw [evalAt,Finset.sum_eq_single_of_mem (slot a b) (Finset.mem_univ _)]
  · simp only [block,↓reduceIte,Int.cast_mul]
    rw [← Finset.sum_mul,← eval_convolution,Finset.mul_sum]
    simp only [mul_assoc]
  · intro k _ ne
    simp [block,Ne.symm ne]

theorem eval_kernel (x y : Fp5Model) (r s : R) :
    evalAt (kernel x y) r s = ∑ a, left x r a * right y r s a := by
  change evalAt (fun k t => ∑ a, ∑ b, block x y a b k t) r s = _
  rw [evalAt_sum (fun a k t => ∑ b, block x y a b k t)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [evalAt_sum (block x y a),right,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_block]
  ring

variable {I J : Type*} [Fintype I] [Fintype J]

theorem eval_D_at (Y : I → J → ℤ) (A : I → Fp5Model) (B : J → Fp5Model) (r s : R) :
    evalAt (D Y A B) r s = ∑ i, ∑ j, (Y i j : R) * evalAt (kernel (A i) (B j)) r s := by
  change evalAt (fun k t => ∑ i, ∑ j, Y i j * kernel (A i) (B j) k t) r s = _
  rw [evalAt_sum (fun i k t => ∑ j, Y i j * kernel (A i) (B j) k t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalAt_sum (fun j k t => Y i j * kernel (A i) (B j) k t)]
  exact Finset.sum_congr rfl fun j _ => evalAt_scale ..

theorem eval_D (Y : I → J → ℤ) (A : I → Fp5Model) (B : J → Fp5Model) (r s : K) :
    eval (D Y A B) r s =
      ∑ i, ∑ j, (Y i j : K) * ∑ a, left (A i) r a * right (B j) r s a := by
  simp only [eval,eval_D_at,eval_kernel]

theorem cast_D (X : I → J → K) (Y : I → J → ℤ) (A : I → Fp5Model) (B : J → Fp5Model)
    (linked : ∀ i j, (Y i j : K) = 4 * X i j) (k : Fin 5) (t : Fin 127) :
    (D Y A B k t : K) = 4 * ∑ i, ∑ j, X i j * (kernel (A i) (B j) k t : K) := by
  simp only [D,Int.cast_sum,Int.cast_mul,linked,mul_assoc,Finset.mul_sum]

theorem eval_D_fp (X : I → J → K) (Y : I → J → ℤ) (A : I → Fp5Model) (B : J → Fp5Model)
    (linked : ∀ i j, (Y i j : K) = 4 * X i j) (r s : K) :
    eval (D Y A B) r s = 4 * separated X A B r s := by
  rw [eval_D]
  simp only [separated,linked,Finset.mul_sum,mul_assoc]
  exact rotate (fun i j a => 4 * (X i j * (left (A i) r a * right (B j) r s a)))

end Cryptix.CertiAkita.LinkLift
