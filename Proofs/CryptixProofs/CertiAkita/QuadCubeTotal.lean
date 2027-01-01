import CryptixProofs.CertiAkita.QuadCubeData

/-!
# Full Boolean product sum over the quadratic extension

The sum of two basis factors vanishes at distinct addresses. At
the same address it equals one. This gives an entry projection
for every matrix in the entire domain, with no support assumption.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadCube

theorem cube_append (f : List L → L) (left : List L) (n : ℕ) (xs : List L) :
    cube (fun ys => f (left ++ ys)) n xs = cube f n (left ++ xs) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [cube,ih,ih,cube]
    simp only [List.append_assoc]

theorem cube_scale (c : L) (f : List L → L) (n : ℕ) (xs : List L) :
    cube (fun ys => c * f ys) n xs = c * cube f n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [cube,ih,ih,cube,mul_add]

theorem cube_sum {I : Type} [Fintype I] (f : I → List L → L) (n : ℕ) (xs : List L) :
    cube (fun ys => ∑ i, f i ys) n xs = ∑ i, cube (f i) n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [cube,ih,ih,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [cube]

private theorem fixed_head (i j : ℕ) (n : ℕ) (r : L) :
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
    (if i.testBit 0 then (0 : L) else 1-0) * (if j.testBit 0 then 0 else 1-0) +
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

private theorem projection_term (n : ℕ) (sel : n = 30 ∨ n = 32)
    (X : Matrix n) (i j a b : Index n) :
    cube (fun xs => basis xs (address n i j) * (basis xs (address n a b) * X a b)) n [] =
      if i = a ∧ j = b then X a b else 0 := by
  have reorder (xs : List L) :
      basis xs (address n i j) * (basis xs (address n a b) * X a b) =
        X a b * (basis xs (address n i j) * basis xs (address n a b)) := by ac_rfl
  simp only [reorder,cube_scale,orthogonal _ _ _ (address_lt n sel i j) (address_lt n sel a b),
    address_iff,mul_ite,mul_one,mul_zero]

theorem projection (n : ℕ) (sel : n = 30 ∨ n = 32) (X : Matrix n) (i j : Index n) :
    cube (fun xs => basis xs (address n i j) * evaluate n X xs) n [] = X i j := by
  simp only [evaluate_flat,Finset.mul_sum,cube_sum,projection_term n sel]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro a _ ne
    simp [Ne.symm ne]

theorem total (n : ℕ) (sel : n = 30 ∨ n = 32) (X Y : Matrix n) :
    cube (product n X Y) n [] = dot n X Y := by
  have expand : product n X Y = fun xs =>
      ∑ i, ∑ j, X i j * (basis xs (address n i j) * evaluate n Y xs) := by
    funext xs
    rw [product,evaluate_flat n X xs,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ac_rfl
  rw [expand]
  simp only [cube_sum,cube_scale,projection n sel,dot]

end Cryptix.CertiAkita.QuadCube
