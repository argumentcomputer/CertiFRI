import CryptixProofs.CertiAkita.QuadPartialData
import CryptixProofs.CertiAkita.QuadTraceConvolution

/-!
# Embedding the 256-coefficient challenge at powers of X⁴

Negacyclic multiplication by the embedded challenge acts separately
on each of the four residues modulo four. The wrap at degree 1024
contributes exactly the sign of the wrap at degree 256.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open QuadField (K)
open QuadTrace (convolution convolutionTerm)

def coefficient (j : Fin 256) (low : Fin 4) : Fin 1024 :=
  ⟨4*j.val+low.val,by omega⟩

def coefficients : Fin 256 × Fin 4 ≃ Fin 1024 where
  toFun x := coefficient x.1 x.2
  invFun r := (⟨r.val/4,by omega⟩,⟨r.val%4,by omega⟩)
  left_inv x := Prod.ext (Fin.ext (by dsimp [coefficient]; omega))
    (Fin.ext (by dsimp [coefficient]; omega))
  right_inv r := Fin.ext (by dsimp [coefficient]; omega)

def iota (c : Fin 256 → K) (r : Fin 1024) : K :=
  if r.val%4 = 0 then c ⟨r.val/4,by omega⟩ else 0

theorem iota_at (c : Fin 256 → K) (j : Fin 256) (low : Fin 4) :
    iota c (coefficient j low) = if low.val = 0 then c j else 0 := by
  have rem : (coefficient j low).val % 4 = low.val := by dsimp [coefficient]; omega
  rw [iota,rem]
  split
  · apply congrArg c
    apply Fin.ext
    dsimp [coefficient]
    omega
  · rfl

theorem iota_zero (c : Fin 256 → K) (j : Fin 256) : iota c (coefficient j 0) = c j := by
  rw [iota_at,ite_eq_left (show (0 : Fin 4).val = 0 from rfl)]

theorem iota_injective : Function.Injective iota := by
  intro c d h
  funext j
  rw [← iota_zero c j,h,iota_zero]

private theorem same_lane (c : Fin 256 → K) (f : Fin 1024 → K)
    (j r : Fin 256) (u : Fin 4) :
    convolutionTerm (iota c) f (coefficient j u) (coefficient r u) =
      convolutionTerm c (fun h => f (coefficient h u)) j r := by
  have test : (coefficient r u).val ≤ (coefficient j u).val ↔ r.val ≤ j.val := by
    dsimp [coefficient]
    omega
  by_cases h : r.val ≤ j.val
  · rw [convolutionTerm,dite_eq_left (test.mpr h),convolutionTerm,dite_eq_left h]
    have low : (⟨(coefficient j u).val-(coefficient r u).val,by omega⟩ : Fin 1024) =
        coefficient ⟨j.val-r.val,by omega⟩ 0 := by
      apply Fin.ext
      dsimp [coefficient]
      omega
    rw [low,iota_zero]
  · have late := mt test.mp h
    rw [convolutionTerm,dite_eq_right late,convolutionTerm,dite_eq_right h]
    have high : (⟨1024+(coefficient j u).val-(coefficient r u).val,by omega⟩ : Fin 1024) =
        coefficient ⟨256+j.val-r.val,by omega⟩ 0 := by
      apply Fin.ext
      dsimp [coefficient]
      omega
    rw [high,iota_zero]

private theorem other_lane (c : Fin 256 → K) (f : Fin 1024 → K)
    (j r : Fin 256) (u v : Fin 4) (ne : v ≠ u) :
    convolutionTerm (iota c) f (coefficient j u) (coefficient r v) = 0 := by
  have different : v.val ≠ u.val := fun eq => ne (Fin.ext eq)
  rw [convolutionTerm]
  split
  · rename_i early
    have off : ((coefficient j u).val-(coefficient r v).val)%4 ≠ 0 := by
      dsimp [coefficient] at early ⊢
      omega
    rw [iota,ite_eq_right off,zero_mul]
  · have off : (1024+(coefficient j u).val-(coefficient r v).val)%4 ≠ 0 := by
      dsimp [coefficient]
      omega
    rw [iota,ite_eq_right off,zero_mul,neg_zero]

theorem carrier_mul (c : Fin 256 → K) (f : Fin 1024 → K) (j : Fin 256) (u : Fin 4) :
    convolution (iota c) f (coefficient j u) =
      convolution c (fun r => f (coefficient r u)) j := by
  rw [convolution,← Equiv.sum_comp coefficients,Fintype.sum_prod_type,convolution]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · exact same_lane c f j r u
  · exact fun v _ ne => other_lane c f j r u v ne

theorem iota_mul (c d : Fin 256 → K) :
    convolution (iota c) (iota d) = iota (convolution c d) := by
  funext k
  obtain ⟨⟨j,u⟩,rfl⟩ := coefficients.surjective k
  change convolution (iota c) (iota d) (coefficient j u) =
    iota (convolution c d) (coefficient j u)
  rw [carrier_mul,iota_at]
  by_cases zero : u.val = 0
  · simp only [iota_at,ite_eq_left zero]
  · simp [convolution,convolutionTerm,iota_at,zero]

end Cryptix.CertiAkita.QuadPartial
