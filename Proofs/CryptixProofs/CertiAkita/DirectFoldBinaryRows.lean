import CryptixProofs.CertiAkita.DirectFoldBinary
import CryptixProofs.CertiAkita.DirectFoldCoefficients

/-!
# The 73,728 physical binary cells

The first level reads two consecutive 32,768-cell blocks. The next
level reads two 4,096-cell blocks. All offsets are relative to four
times the row count, after the main nibble lanes. The support ends
strictly before the evaluation, image and contraction rows.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F L model)
open QuadSuccessor.Radix16.Fusion (transpose)
open DigitCheck (Shape)

private theorem twist_outside {k o d : ℕ} (out : o+d ≤ k) (v : ℕ → E) (j : Fin d) :
    twist (spike k) o v j = 0 := by
  unfold twist transpose
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold QuadTrace.shifted
  split <;> dsimp only <;> rw [spike,ite_eq_right (by omega)] <;> simp

theorem binarySlot_zero {k o d : ℕ} (out : o+304 ≤ k) (dim : d = 32 ∨ d = 16)
    (setup : Array F) (j : ℕ) (i : Fin d) :
    binarySlot (spike k) setup o d j i = 0 := by
  unfold binarySlot
  dsimp only
  split
  · rw [twist_outside (by omega),spike,ite_eq_right (by omega),zero_mul,sub_zero]
  · rw [twist_outside (by omega),spike,ite_eq_right (by omega),zero_mul,add_zero]

private theorem binaryLevel_zero {k d : ℕ} (hk : 608 ≤ k) (dim : d = 32 ∨ d = 16)
    (setup : Array F) (count off : ℕ) (chi : ℕ → L) :
    binaryLevel (spike k) setup d count off chi = 0 := by
  unfold binaryLevel
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  dsimp only
  rw [binarySlot_zero (by omega) dim,binarySlot_zero (by omega) dim,zero_mul,zero_mul,add_zero]

theorem binaryAt_zero {k : ℕ} (hk : 608 ≤ k) (setup : Array F) (chi : ℕ → L) :
    binaryAt (spike k) setup chi = 0 := by
  unfold binaryAt
  rw [binaryLevel_zero hk (.inl rfl),binaryLevel_zero hk (.inr rfl),add_zero]

theorem binary_zero {k : ℕ} (hk : 608 ≤ k) (setup : Array F) (chi : ℕ → E) :
    binary (spike k) setup chi = 0 :=
  binaryAt_zero hk setup _

theorem bit_against (s : Shape) (u : Array F) {j : ℕ} (hj : j < 73728) :
    against s u (fun xs => model (bit xs s.rows j)) = cell u (4*s.rows+j) := by
  have bound := s.fits.2.1
  unfold Shape.active at bound
  let k : Fin (2^(s.n+2)) := ⟨4*s.rows+j,by omega⟩
  unfold against
  dsimp only
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [bit_at (shape_facts s).1 k.isLt hj s.fits.1,
      ite_eq_left (show k.val=4*s.rows+j by rfl),one_mul]
  · intro i _ ne
    rw [bit_at (shape_facts s).1 i.isLt hj s.fits.1,
      ite_eq_right (fun eq => ne (Fin.ext eq)),zero_mul]

private theorem binaryLevel_against (w : ℕ → L) (s : Shape) (u setup : Array F)
    (d count off : ℕ) (fit : off+count*d+count*d ≤ 73728) :
    against s u (fun xs => binaryLevel w setup d count off (fun j => model (bit xs s.rows j))) =
      binaryLevel w setup d count off (fun j => cell u (4*s.rows+j)) := by
  unfold against binaryLevel
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have block := Nat.mul_le_mul_left d i.isLt
  rw [Nat.mul_succ,Nat.mul_comm d count] at block
  have lo : off+(d*i.val+j.val) < 73728 := by omega
  have hi : off+count*d+(d*i.val+j.val) < 73728 := by omega
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← bit_against s u lo,← bit_against s u hi]
  rfl

theorem binary_against (w : ℕ → L) (s : Shape) (u setup : Array F) :
    against s u (fun xs => binary w setup (bit xs s.rows)) =
      binaryAt w setup (fun j => cell u (4*s.rows+j)) := by
  unfold binary binaryAt
  rw [← binaryLevel_against w s u setup 32 1024 0 (by decide),
    ← binaryLevel_against w s u setup 16 256 65536 (by decide)]
  simp only [against,add_mul,Finset.sum_add_distrib]

end Cryptix.CertiAkita.Direct.Product.Fold
