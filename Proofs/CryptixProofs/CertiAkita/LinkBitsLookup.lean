import CryptixProofs.CertiAkita.LinkBitsTable
import CryptixProofs.CertiAkita.LinkLiftData

/-!
# The eight byte tables evaluate one canonical Goldilocks word

The running power crosses byte boundaries. Table j contributes precisely
bits 8j through 8j+7, with the original exponents. The five words are
read in the executable extension field's basis order.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Cryptix.CertiFRI.P3
open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_one scalar_zero scalar_add)

private def tables (r : F) (n : ℕ) : ByteState :=
  (List.range n).foldl (fun s j => byte r j s 8) (Array.mkEmpty 2048,1)

attribute [local irreducible] byte

private theorem tables_spec (r : F) (n : ℕ) :
    (tables r n).1.size = n*256 ∧ scalar (tables r n).2 = scalar r ^ (n*8) ∧
    ∀ j, j < n → ∀ x, x < 256 →
      scalar ((tables r n).1.getD (j*256+x) 0) = bytePoly (scalar r) j 8 x := by
  induction n with
  | zero => exact ⟨rfl,by simp [tables,scalar_one],fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  | succ n ih =>
    obtain ⟨size,power,entries⟩ := ih
    obtain ⟨size',power',keep,insert⟩ := byte_spec r n _ size power 8
    have next : tables r (n+1) = byte r n (tables r n) 8 := by
      simp only [tables,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [next,Nat.succ_mul,Nat.succ_mul]
    refine ⟨size',power',?_⟩
    intro j hj x hx
    by_cases past : j < n
    · rw [keep _ (by omega)]
      exact entries _ past _ hx
    · obtain rfl : j = n := by omega
      exact insert x hx

private theorem byteStep_eq (r : F) (j : ℕ) :
    byteStep r j = fun s b =>
      ((List.range (2^b)).foldl (fun a i => a.push (a.getD (j*256+i) 0 + s.2)) s.1,
        s.2*r) := by
  funext s b
  rfl

private theorem byteValues_eq (r : F) : byteValues r = (tables r 8).1 := by
  simp only [byteValues,range_fold,pure_bind,Id.run_pure,tables,byte,byteStep_eq,Prod.mk.eta]

attribute [local irreducible] tables byteValues

theorem byteValues_size (r : F) : (byteValues r).size = 2048 := by
  rw [byteValues_eq,(tables_spec _ _).1]

theorem byteValues_at (r : F) (j x : ℕ) (hj : j < 8) (hx : x < 256) :
    scalar ((byteValues r).getD (256*j+x) 0) = bytePoly (scalar r) j 8 x := by
  rw [byteValues_eq,Nat.mul_comm 256 j]
  exact (tables_spec r 8).2.2 j hj x hx

theorem fold_sum (n : ℕ) (step : F → ℕ → F) (term : ℕ → K) (init : F)
    (h : ∀ a i, i < n → scalar (step a i) = scalar a + term i) :
    scalar ((List.range n).foldl step init) = scalar init + ∑ i : Fin n, term i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      h _ n (Nat.lt_succ_self _),ih (fun a i hi => h a i (by omega)),
      Fin.sum_univ_castSucc,add_assoc]
    rfl

def wordPoly (r : K) (word : ℕ) :=
  ∑ u : Fin 64, if word.testBit u.val then r^u.val else 0

theorem split_word (r : K) (word : ℕ) :
    (∑ j : Fin 8, bytePoly r j.val 8 ((word >>> (j.val*8)) % 256)) = wordPoly r word := by
  rw [wordPoly,← Equiv.sum_comp (finProdFinEquiv (m := 8) (n := 8))
    (fun u : Fin 64 => if word.testBit u.val then r^u.val else 0),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bytePoly,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  have slot : (finProdFinEquiv (j,b)).val = b.val + j.val*8 := by
    change b.val + 8*j.val = _
    rw [Nat.mul_comm 8]
  rw [Nat.shiftRight_eq_div_pow,show 256 = 2^8 by rfl,Nat.testBit_mod_two_pow,
    decide_eq_true b.isLt,Bool.true_and,Nat.testBit_div_two_pow,slot,Nat.add_comm b.val]

theorem scalar_bits (r : F) (word : ℕ) :
    scalar (bits (byteValues r) word) = wordPoly (scalar r) word := by
  have loop : bits (byteValues r) word =
      (List.range 8).foldl (fun a i =>
        a + (byteValues r).getD (256*i + ((word >>> (i*8)) % 256)) 0) 0 := by
    simp only [bits,range_fold,pure_bind,Id.run_pure]
  rw [loop,← split_word]
  refine (fold_sum 8 _ (fun j => bytePoly (scalar r) j 8 ((word >>> (j*8)) % 256))
    0 ?_).trans (by rw [scalar_zero,zero_add])
  intro a i hi
  rw [scalar_add,byteValues_at _ i _ hi (Nat.mod_lt _ (by decide))]

theorem component_word (x : GoldilocksExt5) (a : Fin 5) :
    (x.toBasis.getD a.val .zero).toNat = (LinkLift.component x.toModel a).val := by
  have same : (x.toBasis.getD a.val .zero).toZMod = LinkLift.component x.toModel a := by
    fin_cases a <;> rfl
  rw [← same]
  exact (ZMod.val_natCast_of_lt (Goldilocks.toNat_lt_order _)).symm

theorem bits_left (r : F) (x : GoldilocksExt5) (a : Fin 5) :
    scalar (bits (byteValues r) (x.toBasis.getD a.val .zero).toNat) =
      LinkLift.left x.toModel (scalar r) a := by
  rw [scalar_bits,component_word,wordPoly,LinkLift.left]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LinkLift.digit_eq]
  split <;> simp

end Cryptix.CertiAkita.LinkKernel
