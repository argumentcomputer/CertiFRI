import CryptixProofs.CertiAkita.QuadPartialDirect

/-!
# Tensor evaluation of the direct scalar row at D addresses

The aligned opening interval has 8 bits of carrier address, 3 bits
of digit, 1 bit of quadratic coordinate and the remaining block
bits. The evaluation factors into four small sums.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open QuadRoot (Profile)
open QuadField (L)
open QuadCube (basis)

theorem d_capacity (a : Profile) : 8*(2*a.width)*256 ≤ a.capacity := by
  unfold Profile.capacity
  omega

def dAddresses (w : ℕ) :
    ((Fin w × Fin 2) × Fin 8) × Fin 256 ≃ Fin (8*(2*w)*256) :=
  (Equiv.prodCongr (dColumns w) (Equiv.refl _)).trans finProdFinEquiv

theorem dAddresses_val {w : ℕ} (b : Fin w) (t : Fin 2) (i : Fin 8) (j : Fin 256) :
    (dAddresses w (((b,t),i),j)).val = dAddress b t i j := by
  change j.val+256*(dColumn b t i).val = _
  rw [dAddress,Nat.mul_comm 256,Nat.add_comm]

theorem dBasis {w : ℕ} (rx : List L) (room : 12 ≤ rx.length)
    (b : Fin w) (t : Fin 2) (i : Fin 8) (j : Fin 256) :
    basis rx (dAddress b t i j) =
      basis (rx.take 8) j.val * (basis ((rx.drop 8).take 3) i.val *
        (basis ((rx.drop 11).take 1) t.val * basis (rx.drop 12) b.val)) := by
  have bot : dAddress b t i j % 2^8 = j.val := by rw [dAddress]; omega
  have dig : dAddress b t i j / 2^8 % 2^3 = i.val := by rw [dAddress,dColumn_val]; omega
  have ext : dAddress b t i j / 2^8 / 2^3 % 2^1 = t.val := by rw [dAddress,dColumn_val]; omega
  have top : dAddress b t i j / 2^8 / 2^3 / 2^1 = b.val := by rw [dAddress,dColumn_val]; omega
  have next : (rx.drop 8).drop 3 = rx.drop 11 := List.drop_drop
  have last : (rx.drop 11).drop 1 = rx.drop 12 := List.drop_drop
  rw [basis_cut rx 8 (by omega),bot,
    basis_cut (rx.drop 8) 3 (by rw [List.length_drop]; omega),dig,next,
    basis_cut (rx.drop 11) 1 (by rw [List.length_drop]; omega),ext,last,top]

def dTensor (a : Profile) (point rx : List L) : L :=
  ∑ b : Fin a.width, ∑ t : Fin 2, ∑ i : Fin 8, ∑ j : Fin 256,
    dWeight a point b t i j * basis rx (dAddress b t i j)

private theorem tensor_sum {w : ℕ} (B : Fin w → L) (T : Fin 2 → L)
    (I : Fin 8 → L) (J : Fin 256 → L) :
    (∑ b, ∑ t, ∑ i, ∑ j, B b * (T t * (I i * J j))) =
      (∑ b, B b) * ((∑ t, T t) * ((∑ i, I i) * ∑ j, J j)) := by
  simp only [← Finset.mul_sum,← Finset.sum_mul]

attribute [local irreducible] basis beta

theorem tensor (a : Profile) (point rx : List L) (room : 12 ≤ rx.length) :
    dTensor a point rx =
      (∑ b : Fin a.width, basis (point.drop (10+a.width.log2)) b.val *
        basis (rx.drop 12) b.val) *
      ((∑ t : Fin 2, beta t * basis ((rx.drop 11).take 1) t.val) *
      ((∑ i : Fin 8, (65536 : L)^i.val * basis ((rx.drop 8).take 3) i.val) *
        ∑ j : Fin 256, basis ((point.drop 2).take 8) j.val * basis (rx.take 8) j.val)) := by
  rw [← tensor_sum,dTensor]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dWeight,dBasis rx room]
  ac_rfl

end Cryptix.CertiAkita.QuadPartial
