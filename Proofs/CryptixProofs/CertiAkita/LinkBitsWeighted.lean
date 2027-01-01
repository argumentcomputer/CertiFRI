import CryptixProofs.CertiAkita.LinkBitsLookup
import CryptixProofs.CertiAkita.LinkBitsSpec
import CryptixProofs.CertiAkita.BookOracleTensor

/-!
# Contraction of the public marginals

The first two loops combine all component pairs and apply the quintic
wrap factor. The descending sign loop makes the first sign product the
coefficient of w and leaves the entire constant term to the moments.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Cryptix.CertiFRI.P3 (Fp5Model)
open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_zero scalar_add scalar_mul)
open BookOracle.Model (scalar_pow)

def pairTerm (s : F) (l h : Partial) (a b : ℕ) : F :=
  let m : F := if 5 ≤ a+b then 3 else 1
  m * l.coeffs.getD a 0 * h.coeffs.getD b 0 * s ^ ((a+b)%5)

def momentProduct (s : F) (l h : Partial) : F :=
  (List.range 5).foldl (fun acc a =>
    (List.range 5).foldl (fun v b => v + pairTerm s l h a b) acc) 0

def reverseProduct (n : ℕ) (f : ℕ → F) (w init : F) :=
  (List.range n).foldl (fun acc j => (acc + f (n-1-j)) * w) init

def signProduct (w : F) (l h : Partial) : F :=
  reverseProduct LinkWire.reportCount (fun i => l.signs.getD i 0 * h.signs.getD i 0) w 0

theorem weighted_parts (s w : F) (l h : Partial) :
    weighted s w l h = 4 * momentProduct s l h + signProduct w l h := by
  simp only [weighted,range_fold,pure_bind,Id.run_pure,momentProduct,pairTerm,
    signProduct,reverseProduct]

theorem pairTerm_model (s : F) (l h : Partial) (a b : Fin 5) :
    scalar (pairTerm s l h a.val b.val) =
      (LinkLift.factor a b : K) * scalar (l.coeffs.getD a.val 0) *
        scalar (h.coeffs.getD b.val 0) * scalar s ^ (LinkLift.slot a b).val := by
  have scale : scalar (if 5 ≤ a.val+b.val then 3 else 1) = (LinkLift.factor a b : K) := by
    unfold LinkLift.factor
    split
    · rw [Int.cast_ofNat]
      rfl
    · rw [Int.cast_one]
      rfl
  rw [pairTerm,scalar_mul,scalar_mul,scalar_mul,scale,scalar_pow]
  rfl

theorem momentProduct_model (s : F) (l h : Partial) :
    scalar (momentProduct s l h) =
      ∑ a : Fin 5, ∑ b : Fin 5, (LinkLift.factor a b : K) *
        scalar (l.coeffs.getD a.val 0) * scalar (h.coeffs.getD b.val 0) *
        scalar s ^ (LinkLift.slot a b).val := by
  let step := fun (acc : F) (a : ℕ) =>
    (List.range 5).foldl (fun v b => v + pairTerm s l h a b) acc
  let term := fun a => ∑ b : Fin 5, scalar (pairTerm s l h a b.val)
  have single (acc : F) (a : ℕ) (_ : a < 5) : scalar (step acc a) = scalar acc + term a :=
    fold_sum 5 (fun v b => v + pairTerm s l h a b)
      (fun b => scalar (pairTerm s l h a b)) acc (fun _ _ _ => scalar_add ..)
  refine (fold_sum 5 step term 0 single).trans ?_
  rw [scalar_zero,zero_add]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => pairTerm_model s l h a b

theorem reverseProduct_model (n : ℕ) (f : ℕ → F) (w init : F) :
    scalar (reverseProduct n f w init) =
      scalar init * scalar w ^ n + ∑ j : Fin n, scalar w ^ (j.val+1) * scalar (f j.val) := by
  induction n generalizing init with
  | zero => simp [reverseProduct]
  | succ n ih =>
    have next : reverseProduct (n+1) f w init = reverseProduct n f w ((init + f n)*w) := by
      have index (j : ℕ) : n - j.succ = n - 1 - j := by omega
      simp only [reverseProduct,List.range_succ_eq_map,List.foldl_cons,List.foldl_map,
        Nat.add_sub_cancel,Nat.sub_zero]
      apply congrArg (fun g : F → ℕ → F => (List.range n).foldl g ((init + f n)*w))
      funext z j
      rw [index j]
    rw [next,ih,scalar_mul,scalar_add,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,pow_succ]
    ring

theorem signProduct_model (w : F) (l h : Partial) :
    scalar (signProduct w l h) =
      ∑ k : Fin 704, scalar w ^ (k.val+1) *
        (scalar (l.signs.getD k.val 0) * scalar (h.signs.getD k.val 0)) := by
  rw [signProduct,reverseProduct_model,scalar_zero,zero_mul,zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scalar_mul]

variable {I J : Type} [Fintype I] [Fintype J]

theorem weighted_eq {s w : F} {r : K} {l h : Partial} {u : I → K} {v : J → K}
    {A : I → Fp5Model} {B : J → Fp5Model} {draws : LinkSign.Signs I J}
    (cl : Coefficients l u A r) (ch : Coefficients h v B r)
    (sl : Signs l u (fun k => (draws k).1)) (sh : Signs h v (fun k => (draws k).2)) :
    scalar (weighted s w l h) = LinkCombined.contract u v A B draws r (scalar s) (scalar w) := by
  have four : scalar (4 : F) = 4 := rfl
  rw [weighted_parts,scalar_add,scalar_mul,four,momentProduct_model,signProduct_model,
    LinkCombined.contract]
  simp only [cl.2,ch.2,sl.2,sh.2]

end Cryptix.CertiAkita.LinkKernel
