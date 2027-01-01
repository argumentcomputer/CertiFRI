import CryptixProofs.CertiAkita.QuadPartial
import CryptixProofs.CertiAkita.QuadMatrixCommitGrid

/-!
# The two coordinates of each quadratic opening

The partial array is stored by block, basis coordinate, then carrier
coefficient. The public D matrix gets eight columns per coordinate
plane in the same order as the other direct commitment matrices.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open QuadRoot (Profile)
open QuadField (F K L scalar)
open QuadMatrixCommit (slot digit digits digits_eq signed_cast recompose)

def plane (z : L) (t : Fin 2) : F :=
  if t.val = 0 then z.re else z.im

def beta (t : Fin 2) : L :=
  if t.val = 0 then 1 else QuadraticAlgebra.omega

theorem coordinates (z : L) :
    (∑ t : Fin 2, beta t * algebraMap K L (scalar (plane z t))) = z := by
  rw [Fin.sum_univ_two]
  change 1 * algebraMap K L z.re + QuadraticAlgebra.omega * algebraMap K L z.im = z
  have eq := QuadraticAlgebra.re_smul_add_im_smul z
  rw [Algebra.smul_def,Algebra.smul_def,mul_one] at eq
  rw [one_mul,mul_comm _ (algebraMap K L z.im)]
  exact eq

theorem radix (x : F) :
    (∑ i : Fin 8, (65536 : L) ^ i.val * algebraMap K L (scalar (digit x i.val))) =
      algebraMap K L (scalar x) := by
  have h := congrArg (algebraMap K L) (recompose x)
  simpa only [signed_cast,map_sum,map_mul,map_pow,map_ofNat] using h

def storage (a : Profile) :
    (Fin a.width × Fin 2) × Fin 256 ≃ Fin (a.width*2*256) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

theorem storage_val (a : Profile) (b : Fin a.width) (t : Fin 2) (j : Fin 256) :
    (storage a ((b,t),j)).val = (2*b.val+t.val)*256+j.val := by
  change j.val+256*(t.val+2*b.val) = _
  rw [Nat.add_comm t.val,Nat.mul_comm 256,Nat.add_comm]

def planes (a : Profile) (T : Partial a) : Array F :=
  Array.ofFn fun k : Fin (a.width*2*256) =>
    let x := (storage a).symm k
    plane (T x.1.1 x.2) x.1.2

theorem planes_size (a : Profile) (T : Partial a) : (planes a T).size = a.width*2*256 :=
  Array.size_ofFn

private theorem array_at {n : ℕ} (f : Fin n → F) (k : Fin n) :
    (Array.ofFn f).getD k.val 0 = f k := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left k.isLt,Option.getD_some]

theorem planes_at (a : Profile) (T : Partial a) (b : Fin a.width) (t : Fin 2) (j : Fin 256) :
    (planes a T).getD ((2*b.val+t.val)*256+j.val) 0 = plane (T b j) t := by
  rw [← storage_val,planes,array_at]
  simp only [Equiv.symm_apply_apply]

def planeSlot {w : ℕ} (b : Fin w) (t : Fin 2) : Fin (2*w) := ⟨2*b.val+t.val,by omega⟩

def dColumn {w : ℕ} (b : Fin w) (t : Fin 2) (i : Fin 8) : Fin (8*(2*w)) :=
  slot (planeSlot b t) i

theorem dColumn_val {w : ℕ} (b : Fin w) (t : Fin 2) (i : Fin 8) :
    (dColumn b t i).val = (2*b.val+t.val)*8+i.val := by
  change 8*(2*b.val+t.val)+i.val = _
  rw [Nat.mul_comm 8]

def dAddress {w : ℕ} (b : Fin w) (t : Fin 2) (i : Fin 8) (j : Fin 256) :=
  (dColumn b t i).val*256+j.val

def dDigit (a : Profile) (T : Partial a) (b : Fin a.width) (t : Fin 2)
    (i : Fin 8) (j : Fin 256) : F :=
  digits (planes a T) 256 (2*a.width) 0 (dColumn b t i) j

theorem dDigit_at (a : Profile) (T : Partial a) (b : Fin a.width) (t : Fin 2)
    (i : Fin 8) (j : Fin 256) :
    dDigit a T b t i j = digit (plane (T b j) t) i.val := by
  rw [dDigit,dColumn,digits_eq,Nat.zero_add]
  change digit ((planes a T).getD ((2*b.val+t.val)*256+j.val) 0) i.val = _
  rw [planes_at]

end Cryptix.CertiAkita.QuadPartial
