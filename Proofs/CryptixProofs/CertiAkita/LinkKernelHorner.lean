import Cryptix.CertiAkita.LinkKernel
import CryptixProofs.CertiAkita.LinkWire
import CryptixProofs.CertiAkita.BookSumLeaf
import CryptixProofs.CertiAkita.LinkSignBatch

/-!
# Signed Horner evaluations for the link opening

Each array position is its power of the scalar challenge. Taking
a contiguous window preserves the exponent within that window,
starting at zero on its first coefficient.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_mul scalar_add scalar_nat scalar_zero)
open LinkWire (Transcript Receipt)


theorem scalar_signed (x : ℤ) : scalar (signed x) = (x : K) := by
  cases x with
  | ofNat n =>
    rw [signed,scalar_nat]
    exact (Int.cast_natCast _).symm
  | negSucc n =>
    have neg (x : F) : scalar (-x) = -scalar x := rfl
    simp only [signed,neg,scalar_nat,Int.cast_negSucc,Nat.cast_add,Nat.cast_one]

theorem foldr_model {A : Type} (f : A → F) (r : F) {n : ℕ} (xs : Fin n → A) :
    scalar ((List.ofFn xs).foldr (fun v acc => f v + r * acc) 0) =
      ∑ i : Fin n, scalar (f (xs i)) * scalar r ^ i.val := by
  induction n with
  | zero => simp [scalar_zero]
  | succ n ih =>
    rw [List.ofFn_succ,List.foldr_cons,scalar_add,scalar_mul,ih,Fin.sum_univ_succ,
      Fin.val_zero,pow_zero,mul_one,Finset.mul_sum]
    apply congrArg (scalar (f (xs 0)) + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ,pow_succ]
    ring

theorem slice_entries {xs : Array ℤ} {start n : ℕ} (live : start + n ≤ xs.size) :
    (xs.extract start (start+n)).toList =
      List.ofFn (fun i : Fin n => xs.getD (start+i.val) 0) := by
  apply List.ext_getElem
  · rw [Array.length_toList,Array.size_extract,List.length_ofFn]
    omega
  · intro i hi _
    rw [Array.getElem_toList,Array.getElem_extract,List.getElem_ofFn]
    exact Array.getElem_eq_getD _

theorem horner_slice (r : F) {xs : Array ℤ} {start n : ℕ}
    (live : start + n ≤ xs.size) :
    scalar (horner r (xs.extract start (start+n))) =
      ∑ i : Fin n, (xs.getD (start+i.val) 0 : K) * scalar r ^ i.val := by
  rw [horner,← Array.foldr_toList,slice_entries live,foldr_model signed]
  simp only [scalar_signed]

theorem horner_array (r : F) {xs : Array ℤ} {n : ℕ} (len : xs.size = n) :
    scalar (horner r xs) = ∑ i : Fin n, (xs.getD i.val 0 : K) * scalar r ^ i.val := by
  have h := horner_slice r (xs := xs) (start := 0) (n := n) (by omega)
  simpa only [Nat.zero_add,Array.extract_eq_self_of_le len.le] using h

end Cryptix.CertiAkita.LinkKernel
