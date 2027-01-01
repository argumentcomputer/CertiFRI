import CryptixProofs.CertiAkita.LinkHistogramBucket

/-!
# Selected sign buckets

A row contributes its weight once to the selected sum exactly when
the indicated bit of that row's byte is set. Eight distinct selections
share one group of 256 natural-number counters.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Cryptix.CertiFRI.P3 (Digest64)
open Fp128 (F q)

def selected (counts : Array ℕ) (k b : ℕ) :=
  if b.testBit (k%8) then counts.getD (256*(k/8)+b) 0 else 0

private theorem add_step (b : Bool) (acc value : ℕ) :
    (if b then (pure (ForInStep.yield (acc + value)) : Id (ForInStep ℕ))
     else pure (ForInStep.yield acc)) =
      pure (ForInStep.yield (acc + if b then value else 0)) := by
  cases b <;> simp

private theorem selected_sum (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun s i => s + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,Finset.sum_range_succ]

theorem readSigns_eq (counts : Array ℕ) (v : F) :
    readSigns counts v = Array.ofFn (n := 704) fun k =>
      let a := ∑ b ∈ Finset.range 256, selected counts k.val b
      Fin.ofNat q (a+a) - v := by
  unfold readSigns
  apply congrArg (Array.ofFn (n := 704))
  funext k
  simp only [add_step,range_fold,pure_bind,Id.run_pure]
  exact congrArg (fun a => Fin.ofNat q (a+a) - v) (selected_sum (selected counts k.val) 256)

def positive (seed : Digest64) (side : ℕ) (weights : Array F) (i k : ℕ) :=
  if (countAt seed side i (k/8)).testBit (k%8) then (weights.getD i 0).val else 0

private theorem select_one (seed : Digest64) (side : ℕ) (weights : Array F) (i k : ℕ) :
    (∑ b ∈ Finset.range 256, if b.testBit (k%8) then
      if countAt seed side i (k/8) = b then (weights.getD i 0).val else 0 else 0) =
      positive seed side weights i k := by
  have live : countAt seed side i (k/8) ∈ Finset.range 256 :=
    Finset.mem_range.mpr (octet_lt _ _)
  rw [Finset.sum_eq_single_of_mem _ live]
  · simp only [positive,ite_true]
  · intro b _ other
    simp [Ne.symm other]

theorem positive_sum (seed : Digest64) (side : ℕ) (weights : Array F) (n : ℕ) (k : Fin 704) :
    (∑ b ∈ Finset.range 256, selected (histogram seed side weights n) k.val b) =
      ∑ i ∈ Finset.range n, positive seed side weights i k.val := by
  have live : k.val / 8 < byteCount := by unfold byteCount LinkWire.reportCount; omega
  calc
    _ = ∑ b ∈ Finset.range 256, ∑ i ∈ Finset.range n,
        if b.testBit (k.val%8) then
          if countAt seed side i (k.val/8) = b then (weights.getD i 0).val else 0
        else 0 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [selected,histogram_bucket _ _ _ _ _ _ live (Finset.mem_range.mp hb)]
      split <;> simp_all only [Finset.sum_const_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => select_one _ _ _ _ _

end Cryptix.CertiAkita.LinkKernel
