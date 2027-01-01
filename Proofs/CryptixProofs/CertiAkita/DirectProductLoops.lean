import Cryptix.CertiAkita.DirectSecond
import CryptixProofs.CertiAkita.QuadCubeDegree

/-!
# Public product kernels over the quadratic field

The counted loops are the ones used by both verifier projections.
The power bank starts at one. The sum visits every index in [0,n).
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

theorem width (n : ℕ) : ([:n] : Std.Legacy.Range).size = n := by
  change (n - 0 + 1 - 1) / 1 = n
  omega

theorem sum_fold (n : ℕ) (f : ℕ → E) :
    sum n f = (List.range n).foldl (fun s i => s + f i) 0 := by
  simp only [sum,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    pure_bind,width,List.range_eq_range']
  rfl

theorem sum_model (n : ℕ) (f : ℕ → E) :
    model (sum n f) = ∑ i : Fin n, model (f i.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => model (f i)),sum_fold]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      QuadField.model_add,ih,Finset.sum_range_succ]

theorem scale_model (a : F) (x : E) :
    model (scale a x) = model x * model (QuadField.embed a) := by
  rw [← QuadField.model_mul]
  apply congrArg model
  change (⟨x.re*a,x.im*a⟩ : E) = ⟨x.re*a+2*x.im*0,x.re*0+x.im*a⟩
  simp

theorem pushed {α : Type} [Inhabited α] (t : Array α) (x : α) (i : ℕ) :
    (t.push x)[i]! = if i = t.size then x else t[i]! := by
  by_cases h : i < t.size
  · rw [getElem!_pos _ _ (by rw [Array.size_push];omega),Array.getElem_push_lt h,
      getElem!_pos t i h,ite_eq_right (by omega)]
  by_cases eq : i = t.size
  · subst i
    rw [getElem!_pos _ _ (by rw [Array.size_push];omega),Array.getElem_push_eq,ite_eq_left rfl]
  · rw [ite_eq_right eq,getElem!_neg (t.push x) i (by rw [Array.size_push];omega),getElem!_neg t i h]

private def bank (x : E) (cap n : ℕ) :=
  (List.range n).foldl (fun b _ => (b.1.push b.2,b.2*x)) ((Array.mkEmpty cap : Array E),(1:E))

private theorem bank_spec (x : E) (cap n : ℕ) :
    (bank x cap n).1.size = n ∧ model (bank x cap n).2 = model x ^ n ∧
    ∀ i : ℕ, i < n → model (bank x cap n).1[i]! = model x ^ i := by
  induction n with
  | zero => simp [bank]
  | succ n ih =>
    have step : bank x cap (n+1) =
        ((bank x cap n).1.push (bank x cap n).2,(bank x cap n).2*x) := by
      unfold bank
      rw [List.range_succ,List.foldl_append]
      rfl
    rw [step]
    refine ⟨by rw [Array.size_push,ih.1],by rw [QuadField.model_mul,ih.2.1,pow_succ],?_⟩
    intro i hi
    rw [pushed,ih.1]
    split
    · next eq => exact eq.symm ▸ ih.2.1
    · exact ih.2.2 _ (by omega)

private theorem powers_bank (x : E) (n : ℕ) : powers x n = (bank x n n).1 := by
  simp only [powers,bank,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    pure_bind,width,List.range_eq_range']
  rfl

theorem powers_size (x : E) (n : ℕ) : (powers x n).size = n := by
  rw [powers_bank]
  exact (bank_spec x n n).1

theorem power_at (x : E) {n i : ℕ} (hi : i < n) :
    model (powers x n)[i]! = model x ^ i := by
  rw [powers_bank]
  exact (bank_spec x n n).2.2 i hi

end Cryptix.CertiAkita.Direct.Product
