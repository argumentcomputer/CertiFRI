import CryptixProofs.CertiAkita.LinkCubePoint

/-!
# Orthogonality of the link basis on the Boolean cube

One Boolean coordinate either kills a pair of distinct low bits or
reduces both addresses by division by two. This gives a projection
formula for one matrix entry, then the exact product sum.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCube

open BookSum (K)
open LinkCombined (Matrix)
open LinkWire (Transcript)
open LinkAxis (Index)

theorem cube_append (f : List K → K) (left : List K) (n : ℕ) (xs : List K) :
    cube (fun ys => f (left ++ ys)) n xs = cube f n (left ++ xs) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [cube,ih,ih,cube]
    simp only [List.append_assoc]

theorem cube_scale (c : K) (f : List K → K) (n : ℕ) (xs : List K) :
    cube (fun ys => c * f ys) n xs = c * cube f n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [cube,ih,ih,cube,mul_add]

theorem cube_sum {I : Type} [Fintype I] (f : I → List K → K) (n : ℕ) (xs : List K) :
    cube (fun ys => ∑ i, f i ys) n xs = ∑ i, cube (f i) n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [cube,ih,ih,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [cube]

private theorem fixed_head (i j : ℕ) (n : ℕ) (r : K) :
    cube (fun xs => basis xs i * basis xs j) n [r] =
      ((if i.testBit 0 then r else 1-r) * (if j.testBit 0 then r else 1-r)) *
        cube (fun xs => basis xs (i/2) * basis xs (j/2)) n [] := by
  have first := cube_append (fun xs => basis xs i * basis xs j) [r] n []
  rw [List.append_nil] at first
  rw [← first,← cube_scale]
  apply congrArg (fun f => cube f n [])
  funext xs
  rw [List.singleton_append,basis_cons,basis_cons]
  ac_rfl

private theorem bit_sum (i j : ℕ) :
    (if i.testBit 0 then (0 : K) else 1-0) * (if j.testBit 0 then 0 else 1-0) +
      (if i.testBit 0 then 1 else 1-1) * (if j.testBit 0 then 1 else 1-1) =
      if i%2 = j%2 then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one i with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one j with b | b <;> simp [Nat.testBit_zero,a,b]

theorem orthogonal (n i j : ℕ) (hi : i < 2^n) (hj : j < 2^n) :
    cube (fun xs => basis xs i * basis xs j) n [] = if i = j then 1 else 0 := by
  induction n generalizing i j with
  | zero =>
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simp [cube,basis]
  | succ n ih =>
    rw [Nat.pow_succ] at hi hj
    rw [cube,List.nil_append,List.nil_append,fixed_head,fixed_head,← add_mul,bit_sum,
      ih _ _ (by omega) (by omega)]
    by_cases low : i%2 = j%2
    · have high : i/2 = j/2 ↔ i = j := by omega
      simp only [ite_eq_left low,one_mul,high]
    · have ne : i ≠ j := by omega
      rw [ite_eq_right low,zero_mul,ite_eq_right ne]

variable {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript}

private theorem projection_term (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32)
    (X : Matrix t) (i j a b : Index t) :
    cube (fun xs => basis xs (address t i j) * (basis xs (address t a b) * X a b)) t.nv [] =
      if i = a ∧ j = b then X a b else 0 := by
  have reorder (xs : List K) :
      basis xs (address t i j) * (basis xs (address t a b) * X a b) =
        X a b * (basis xs (address t i j) * basis xs (address t a b)) := by ac_rfl
  simp only [reorder,cube_scale,orthogonal _ _ _ (address_shape t sel i j) (address_shape t sel a b),
    address_iff,mul_ite,mul_one,mul_zero]

theorem projection_shape (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32) (X : Matrix t)
    (i j : Index t) :
    cube (fun xs => basis xs (address t i j) * evaluate X xs) t.nv [] = X i j := by
  simp only [evaluate,Finset.mul_sum,cube_sum,projection_term t sel]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro a _ ne
    simp [Ne.symm ne]

theorem projection (h : LinkWire.Receipt nv ctx root air wire t) (X : Matrix t)
    (i j : Index t) :
    cube (fun xs => basis xs (address t i j) * evaluate X xs) t.nv [] = X i j :=
  projection_shape t (selected h) X i j

theorem total_shape (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32) (X Y : Matrix t) :
    cube (product X Y) t.nv [] = LinkCombined.dot X Y := by
  have expand : product X Y = fun xs =>
      ∑ i, ∑ j, X i j * (basis xs (address t i j) * evaluate Y xs) := by
    funext xs
    rw [product,evaluate,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ac_rfl
  rw [expand]
  simp only [cube_sum,cube_scale,projection_shape t sel,LinkCombined.dot]

theorem total (h : LinkWire.Receipt nv ctx root air wire t) (X Y : Matrix t) :
    cube (product X Y) t.nv [] = LinkCombined.dot X Y :=
  total_shape t (selected h) X Y

end Cryptix.CertiAkita.LinkCube
