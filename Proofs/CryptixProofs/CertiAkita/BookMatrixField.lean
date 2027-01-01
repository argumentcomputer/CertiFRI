import CryptixProofs.CertiAkita.BookMatrix
import CryptixProofs.CertiAkita.BookSumRound

/-!
# Signed terminal matrix coefficients in the prime field

Each output coefficient is a sum over the 256 source rings and all 64
coefficients of the corresponding public matrix entry. For indices
wrapping past degree 63 the product changes sign by X^64 = -1.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookMatrix

open Fp128 (F q)
open Fp128.Ext (scalar)
open BookSum (K scalar_zero scalar_mul scalar_sub)

theorem centered_eq (x : Int) : scalar (centered x) = (x : K) := by
  cases x with
  | ofNat n => rfl
  | negSucc n => rw [Int.cast_negSucc]; rfl

private theorem scalar_sum (n : Nat) (f : Nat → F) :
    scalar (Poly.sum n f) = ∑ i : Fin n, scalar (f i.val) := by
  induction n with
  | zero => rw [Poly.sum,Finset.univ_eq_empty,Finset.sum_empty,scalar_zero]
  | succ n ih =>
    rw [Poly.sum,BookSum.scalar_add,ih,Fin.sum_univ_castSucc]
    rfl

theorem negacyclic (x y : Poly q 64) (k : Fin 64) :
    scalar (Poly.mul x y k) =
      ∑ t : Fin 64, scalar (x t) *
        (if h : t.val ≤ k.val then scalar (y ⟨k.val - t.val,by omega⟩)
         else -scalar (y ⟨64 + k.val - t.val,by omega⟩)) := by
  rw [Poly.mul,scalar_sub,Poly.conv,Poly.conv,scalar_sum,scalar_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have live : t.val ≤ 64 + k.val := by omega
  have low : k.val - t.val < 64 := by omega
  by_cases h : t.val ≤ k.val
  · have high : ¬64 + k.val - t.val < 64 := by omega
    simp only [h,live,↓reduceIte,↓reduceDIte,Poly.read,t.isLt,low,high,
      Fin.mul_zero,scalar_zero,sub_zero,scalar_mul]
  · have high : 64 + k.val - t.val < 64 := by omega
    simp only [h,live,↓reduceIte,↓reduceDIte,Poly.read,t.isLt,high,
      scalar_zero,zero_sub,scalar_mul,mul_neg]

/-- Explicit row-major formula independent of the packed arithmetic. -/
def coefficient (s : Vector F 65536) (z : Vector Int 16384) (i : Fin 4) (k : Fin 64) : K :=
  ∑ j : Fin 256, ∑ t : Fin 64,
    scalar (s.get ⟨(i.val*256 + j.val)*64 + t.val,Poly.setup_index i j t⟩) *
      (if h : t.val ≤ k.val then
        (z.get ⟨j.val*64 + (k.val - t.val),by omega⟩ : K)
       else
        -(z.get ⟨j.val*64 + (64 + k.val - t.val),by omega⟩ : K))

theorem action_eq (s : Vector F 65536) (z : Vector Int 16384) (i : Fin 4) (k : Fin 64) :
    scalar (Poly.action (matrix s) (columns z) i k) = coefficient s z i k := by
  rw [Poly.action,Poly.addRows,scalar_sum,coefficient]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Poly.column,j.isLt,↓reduceDIte,negacyclic,matrix,columns,centered_eq]

theorem mul?_correct {z : Array Int} {out : Array F} (ok : mul? z = some out) :
    ∃ size : z.size = 16384, ∃ s, Fp128.setup? Fp128.seed = some s ∧
      out.size = 256 ∧ ∀ (i : Fin 4) (k : Fin 64),
        (out[i.val*64+k.val]?).map scalar = some (coefficient s ⟨z,size⟩ i k) := by
  obtain ⟨size,_,s,setup,len,rows⟩ := (mul?_iff ..).mp ok
  refine ⟨size,s,setup,len,fun i k => ?_⟩
  rw [rows,Option.map_some,action_eq]

end Cryptix.CertiAkita.BookMatrix
