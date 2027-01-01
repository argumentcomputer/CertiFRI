import CryptixProofs.CertiAkita.QuadTraceEmbedData

/-!
# Multiplicativity of the quadratic scalar embedding

At residue zero the four correlation formulas give the real part,
the imaginary part, zero and the negated imaginary part. At any
other residue every term of the physical convolution vanishes.
The product identity uses no division by two.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadTrace

variable {F : Type*} [Field F] {n : ℕ}

theorem embed_unit (n : ℕ) :
    embed (n := n) (1 : E F) = fun j => if j.val = 0 then 1 else 0 := by
  funext j
  simp [embed,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem embed_add (n : ℕ) (x y : E F) :
    embed (n := n) (x+y) = embed x + embed y := by
  funext j
  simp only [embed,Pi.add_apply,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  split_ifs <;> ring

private theorem origin (hn : 0 < n) (a : Fin 4) :
    blockIndex a ⟨0,hn⟩ = offset hn a := by
  apply Fin.ext
  rw [blockIndex_val,offset_val,Nat.add_zero]

private theorem at_origin (hn : 0 < n) (x : E F) (a : Fin 4) :
    blocks (embed x) a ⟨0,hn⟩ = embed x (offset hn a) := by
  rw [blocks,origin hn]

private theorem product_lane (hn : 0 < n) (x y : E F) (k : Fin 4) :
    convolution (embed x) (embed y) (offset hn k) =
      lane (blocks (embed x)) (blocks (embed y)) k ⟨0,hn⟩ := by
  have eq := coeff_flat hn (embed x) (embed y) k
  rw [sigma_embed hn] at eq
  rw [← eq,coeff,Finset.sum_eq_single_of_mem (⟨0,hn⟩ : Fin n) (Finset.mem_univ _)]
  intro i _ ne
  have nz : i.val ≠ 0 := fun h => ne (Fin.ext h)
  simp only [lane,embed_residue y _ i nz,mul_zero,Finset.sum_const_zero]

theorem embed_mul_offset (hn : 0 < n) (x y : E F) (k : Fin 4) :
    convolution (embed x) (embed y) (offset hn k) = embed (x*y) (offset hn k) := by
  rw [product_lane hn]
  have four : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> decide
  rcases four with rfl | rfl | rfl | rfl
  · rw [lane_zero,embed_zero hn]
    simp only [at_origin hn,embed_zero hn,embed_one hn,embed_two hn,embed_three hn,
      QuadraticAlgebra.re_mul]
    ring
  · rw [lane_one,embed_one hn]
    simp only [at_origin hn,embed_zero hn,embed_one hn,embed_two hn,embed_three hn,
      QuadraticAlgebra.im_mul]
    ring
  · rw [lane_two,embed_two hn]
    simp only [at_origin hn,embed_zero hn,embed_one hn,embed_two hn,embed_three hn]
    ring
  · rw [lane_three,embed_three hn]
    simp only [at_origin hn,embed_zero hn,embed_one hn,embed_two hn,embed_three hn,
      QuadraticAlgebra.im_mul]
    ring

private theorem shifted_swap {D : ℕ} (P : Fin D → F) (i j : Fin D) :
    shifted P i j = shifted P j i := by
  simp only [shifted,Nat.add_comm j.val i.val]

private theorem shifted_zero (hn : 0 < n) (x : E F) (k a : Fin 4)
    (i : Fin n) (nz : i.val ≠ 0) :
    shifted (embed x) (blockIndex k i) (offset hn a) = 0 := by
  rw [shifted_swap,shift_flat hn,shiftBlock]
  split
  · exact embed_residue x _ i nz
  · rw [embed_residue x _ i nz,neg_zero]

theorem embed_mul_off (hn : 0 < n) (x y : E F) (k : Fin 4)
    (i : Fin n) (nz : i.val ≠ 0) :
    convolution (embed x) (embed y) (blockIndex k i) = 0 := by
  have eq := convolution_inverse (embed x) (embed y) (blockIndex k i)
  rw [sigma_embed hn] at eq
  rw [eq,← Equiv.sum_comp (finProdFinEquiv (m := 4) (n := n)),Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => ?_
  change shifted (embed x) (blockIndex k i) (blockIndex a j) * blocks (embed y) a j = 0
  by_cases zero : j.val = 0
  · obtain rfl : j = ⟨0,hn⟩ := Fin.ext zero
    rw [origin hn,shifted_zero hn x k a i nz,zero_mul]
  · rw [embed_residue y a j zero,mul_zero]

theorem embed_mul (hn : 0 < n) (x y : E F) :
    convolution (embed (n := n) x) (embed y) = embed (x*y) := by
  funext j
  obtain ⟨⟨k,i⟩,rfl⟩ := (finProdFinEquiv (m := 4) (n := n)).surjective j
  change convolution (embed x) (embed y) (blockIndex k i) = embed (x*y) (blockIndex k i)
  by_cases zero : i.val = 0
  · obtain rfl : i = ⟨0,hn⟩ := Fin.ext zero
    rw [origin hn,embed_mul_offset hn]
  · exact (embed_mul_off hn x y k i zero).trans (embed_residue (x*y) k i zero).symm

end Cryptix.CertiAkita.QuadTrace
