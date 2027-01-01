import CryptixProofs.CertiAkita.DirectFoldResponse
import CryptixProofs.CertiAkita.DirectFoldOrder

/-!
# Response image and contraction at individual direct fold rows

Both blocks read the same response tensor over the quadratic field.
The contraction selects exactly the four residues of a carrier
coefficient. Outside these two blocks the response vanishes.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)

open QuadTrace (convolution convolutionTerm)
open QuadPartial (coefficient coefficients)

def responseZ (m limbs : ℕ) (radix low high : Array E) (i : Fin m) (k : Fin 1024) : L :=
  model low[k.val]! * model (sum limbs fun j => radix[j]! * high[limbs*i.val+j]!)

def responseImage {m : ℕ} (setup : Array F) (z : Fin m → Fin 1024 → L) (j : Fin 1024) :=
  ∑ i : Fin m, convolution (z i)
    (fun k => model (QuadField.embed setup[1024*i.val+k.val]!)) j

def responseContract {m : ℕ} (factor : ℕ → E) (source : Array E)
    (z : Fin m → Fin 1024 → L) (j : Fin 256) :=
  ∑ i : Fin m, ∑ a : Fin 4,
    model source[a.val]! * model (factor i.val) * z i (coefficient j a)

private theorem image_dot (w : ℕ → L) (setup : Array F) (start : ℕ) (low : Array E) :
    dot w 609 1024 setup start (fun k => low[k]!) =
      ∑ k : Fin 1024, w (609+k.val) * convolution (fun u => model low[u.val]!)
        (fun r => model (QuadField.embed setup[start+r.val]!)) k :=
  (QuadSuccessor.Radix16.Fusion.transpose_dot (fun k : Fin 1024 => w (609+k.val))
    (fun u => model low[u.val]!)
    (fun r => model (QuadField.embed setup[start+r.val]!))).symm

private theorem image_off (k : ℕ) (out : k < 609 ∨ 1633 ≤ k)
    (setup : Array F) (start : ℕ) (low : Array E) :
    dot (spike k) 609 1024 setup start (fun i => low[i]!) = 0 := by
  rw [image_dot]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [spike,ite_eq_right (by omega),zero_mul]

private theorem contract_off (k : ℕ) (out : k < 1633 ∨ 1889 ≤ k)
    (low source : Array E) :
    (∑ i : Fin 1024, model (low[i.val]! * source[i.val%4]!) * spike k (1633+i.val/4)) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [spike,ite_eq_right (by omega),mul_zero]

private theorem contract_on (j : Fin 256) (low source : Array E) :
    (∑ i : Fin 1024,
      model (low[i.val]! * source[i.val%4]!) * spike (1633+j.val) (1633+i.val/4)) =
      ∑ a : Fin 4, model low[(coefficient j a).val]! * model source[a.val]! := by
  have rem (i : Fin 256) (a : Fin 4) : (coefficient i a).val%4 = a.val := by
    dsimp [coefficient]
    omega
  have quot (i : Fin 256) (a : Fin 4) : (coefficient i a).val/4 = i.val := by
    dsimp [coefficient]
    omega
  have pair (i : Fin 256) (a : Fin 4) : coefficients (i,a) = coefficient i a := rfl
  rw [← Equiv.sum_comp coefficients,Fintype.sum_prod_type]
  simp only [pair,rem,quot,spike,Nat.add_right_inj,Fin.val_inj,QuadField.model_mul]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro i _ ne
    simp [ne]

private theorem image_scale {d : ℕ} (u v : Fin d → L) (j : Fin d) (s : L) :
    convolution u v j * s = convolution (fun k => u k * s) v j := by
  unfold convolution
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold convolutionTerm
  split <;> ring

variable (setup : Array F) (m limbs : ℕ) (factor : ℕ → E) (source radix low high : Array E)

theorem response_image (j : Fin 1024) :
    responseRow (spike (609+j.val)) setup 1024 m limbs factor source radix low high =
      responseImage setup (responseZ m limbs radix low high) j := by
  unfold responseRow responseImage
  dsimp only
  rw [contract_off _ (by omega) low source]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_zero, add_zero, image_dot]
  have single (v : Fin 1024 → L) :
      (∑ k : Fin 1024, spike (609+j.val) (609+k.val) * v k) = v j := by
    simp [spike,Fin.val_inj]
  rw [single]
  exact image_scale _ _ _ _

theorem response_contraction (j : Fin 256) :
    responseRow (spike (1633+j.val)) setup 1024 m limbs factor source radix low high =
      responseContract factor source (responseZ m limbs radix low high) j := by
  unfold responseRow responseContract
  dsimp only
  rw [contract_on]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [image_off _ (by omega),zero_add,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold responseZ
  ring

theorem response_else (k : ℕ) (out : k < 609 ∨ 1889 ≤ k) :
    responseRow (spike k) setup 1024 m limbs factor source radix low high = 0 := by
  unfold responseRow
  dsimp only
  rw [contract_off k (by omega) low source]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [image_off k (by omega),mul_zero,add_zero,zero_mul]

end Cryptix.CertiAkita.Direct.Product.Fold
