import CryptixProofs.CertiAkita.LinkBitsLookup
import CryptixProofs.CertiAkita.LinkBitsSpec

/-!
# The five limb evaluations in an executable marginal

Each pass updates every component once. The weight and the canonical
Goldilocks word are taken at the same axis index. These are the linear
forms used in the public contraction.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Cryptix.CertiFRI.P3
open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_zero scalar_add scalar_mul)

private theorem update_at (f : ℕ → F) (a : Array F) (i k : ℕ) (live : k < a.size) :
    (update f a i).getD k 0 =
      if i = k then a.getD k 0 + f k else a.getD k 0 := by
  simp only [update,Array.getD_eq_getD_getElem?,Array.getElem?_modify,
    Array.getElem?_eq_getElem live]
  split
  · next eq => subst i; rfl
  · rfl

private theorem updates (f : ℕ → F) (a : Array F) (n : ℕ) :
    let out := (List.range n).foldl (update f) a
    out.size = a.size ∧ ∀ k, k < a.size →
      out.getD k 0 = if k < n then a.getD k 0 + f k else a.getD k 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨size,read⟩ := ih
    dsimp only
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨by rw [update,Array.size_modify,size],?_⟩
    intro k live
    rw [update_at _ _ _ _ (by rwa [size]),read k live]
    by_cases same : n = k
    · subst k
      simp
    · have keep : k < n+1 ↔ k < n := by omega
      simp only [ite_eq_right same,keep]

attribute [local irreducible] addLimbs contribution update

private theorem addLimbs_spec (table weights : Array F) (axis : Array GoldilocksExt5)
    (a : Array F) (n : ℕ) :
    (addLimbs table weights axis a n).size = a.size ∧ ∀ k, k < a.size →
      (addLimbs table weights axis a n).getD k 0 =
        if k < 5 then a.getD k 0 + contribution table weights axis n k else a.getD k 0 := by
  rw [addLimbs]
  exact updates (contribution table weights axis n) a 5

theorem coefficients_spec (table weights : Array F) (axis : Array GoldilocksExt5) (n : ℕ) :
    (coefficients table weights axis n).size = 5 ∧
    ∀ k : Fin 5, scalar ((coefficients table weights axis n).getD k.val 0) =
      ∑ i : Fin n, scalar (contribution table weights axis i.val k.val) := by
  induction n with
  | zero => simp [coefficients,scalar_zero,Array.getD_eq_getD_getElem?]
  | succ n ih =>
    obtain ⟨size,read⟩ := ih
    have step : coefficients table weights axis (n+1) =
        addLimbs table weights axis (coefficients table weights axis n) n := by
      simp only [coefficients,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    obtain ⟨len,get⟩ := addLimbs_spec table weights axis (coefficients table weights axis n) n
    rw [step]
    refine ⟨len.trans size,?_⟩
    intro k
    rw [get k.val (by rw [size]; exact k.isLt),ite_eq_left k.isLt,scalar_add,read k,
      Fin.sum_univ_castSucc]
    rfl

attribute [local irreducible] marginal coefficients byteValues bits

theorem marginal_coeffs {seed : Digest64} {side n : ℕ} {r : F} {weights : Array F}
    {axis : Array GoldilocksExt5} {z : Fin n → K} {A : Fin n → Fp5Model}
    (dim : axis.size = n) (e : ∀ i : Fin n, scalar (weights.getD i.val 0) = z i)
    (a : ∀ i : Fin n, (axis.getD i.val GoldilocksExt5.zero).toModel = A i) :
    Coefficients (marginal seed side (byteValues r) weights axis) z A (scalar r) := by
  obtain ⟨size,read⟩ := coefficients_spec (byteValues r) weights axis n
  rw [Coefficients,marginal_eq,dim]
  refine ⟨size,fun k => ?_⟩
  rw [read k,LinkCombined.linear]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contribution,scalar_mul,e i,bits_left r _ k,a i]

end Cryptix.CertiAkita.LinkKernel
