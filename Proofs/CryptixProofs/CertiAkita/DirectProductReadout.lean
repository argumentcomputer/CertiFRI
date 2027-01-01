import CryptixProofs.CertiAkita.DirectProductRows

/-!
# All five openings in the high powers of the executable product

The binary lane starts at the actual nibble suffix, and its
contribution is computed independently of the four main lanes.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape lanes Opened)
open QuadSuccessor.Radix16.RangeSum (bits bits_size basis_bits chi chi_bits)
open QuadSuccessor.Nibble (value)
open QuadField (scalar)

def bitWeight (count : ℕ) (c : Claims) (xs : List E) :=
  sum 73728 (fun k => bit xs count k * (grid c.point).get (count+k))

theorem binary_eq (s : Shape) (u : Array F) (len : u.size = s.active)
    (c : Claims) (hc : c.point.length = s.n) :
    weighted s u (bitWeight s.rows c) = readout s u c 0 := by
  have width := (shape_facts s).1
  have room := s.fits.1
  have entry (i : Fin (2^(s.n+2))) (j : Fin 73728) :
      model (bit (corner (s.n+2) i.val) s.rows j.val *
        (grid c.point).get (s.rows+j.val)) =
      (if i.val = 4*s.rows+j.val then 1 else 0) * basis (c.point.map model) (s.rows+j.val) := by
    rw [QuadField.model_mul, bit_at width i.isLt j.isLt room,
      grid_at c.point (by omega) (by rw [hc];omega)]
  rw [binary_at s u len]
  unfold weighted bitWeight
  simp only [sum_model,entry,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have bound := s.fits.2.1
  unfold Shape.active at bound
  let k : Fin (2^(s.n+2)) := ⟨4*s.rows+j.val,by omega⟩
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [ite_eq_left (show k.val=4*s.rows+j.val by rfl),one_mul]
  · intro i _ ne
    rw [ite_eq_right (fun eq => ne (Fin.ext eq)),zero_mul,zero_mul]

def mix (a : E) (f : Fin 5 → L) := ∑ i, model a ^ (1889+i.val) * f i

theorem upper_eq (s : Shape) (u : Array F) (len : u.size = s.active)
    (c : Claims) (hc : c.point.length = s.n) (a : E) :
    weighted s u (fun xs => checkWeight (bank a) c xs s.rows) = mix a (readout s u c) := by
  have combined : weighted s u (fun xs => checkWeight (bank a) c xs s.rows) =
      weighted s u (mainWeight s.rows a c) +
        model a ^ 1889 * weighted s u (bitWeight s.rows c) := by
    unfold weighted
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [checkWeight,QuadField.model_add,add_mul,QuadField.model_mul (bank a)[1889]!,
      power_at _ (by decide : 1889 < 1894),mul_assoc]
    rfl
  rw [combined,main_eq s u c hc,binary_eq s u len c hc,mix,Fin.sum_univ_succ,add_comm]
  congr 1

theorem reported_eq (c : Claims) (a : E) :
    model (reported (bank a) c) = mix a (fun i => model (c.values i)) := by
  rw [reported,sum_model,mix]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QuadField.model_mul,power_at _ (by omega : 1889+i.val < 1894),
    show Fin.ofNat 5 i.val = i by simp]

theorem weighted_sub (s : Shape) (u : Array F) (f g : List E → E) :
    weighted s u (fun xs => f xs - g xs) = weighted s u f - weighted s u g := by
  simp only [weighted,QuadField.model_sub,sub_mul,Finset.sum_sub_distrib]

end Cryptix.CertiAkita.Direct.Product
