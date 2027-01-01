import CryptixProofs.CertiAkita.LinkBitsSpec

/-!
# Counts for the public sign bytes

Each byte position has its own 256 buckets. The prover supplies no
histogram. The algorithm sums the equality weights as natural numbers
and reduces only after selecting the buckets for one probe.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Cryptix.CertiFRI.P3 (Digest64)
open Fp128 (F)
open LinkWire (signBytes)

def octet (bytes : ByteArray) (j : ℕ) := (bytes[j]?.getD 0).toNat

theorem octet_lt (bytes : ByteArray) (j : ℕ) : octet bytes j < 256 :=
  UInt8.toNat_lt _

private theorem location (bytes : ByteArray) (j k b : ℕ) (hb : b < 256) :
    256*j + octet bytes j = 256*k + b ↔ j = k ∧ octet bytes k = b := by
  have h := octet_lt bytes j
  constructor
  · intro eq
    have : j = k := by omega
    subst j
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,eq⟩
    rw [eq]

private theorem steps_size (bytes : ByteArray) (w : F) (a : Array ℕ) (n : ℕ) :
    ((List.range n).foldl (countStep bytes w) a).size = a.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      countStep,Array.size_modify,ih]

private theorem chosen (x w : ℕ) (c : Prop) [Decidable c] :
    (if c then (some x).map (· + w) else some x).getD 0 =
      (some x).getD 0 + (if c then w else 0) := by
  by_cases h : c <;> simp [h]

private theorem step_value (bytes : ByteArray) (w : F) (a : Array ℕ)
    (k b j : ℕ) (hb : b < 256) (live : 256*k+b < a.size) :
    (countStep bytes w a j).getD (256*k+b) 0 = a.getD (256*k+b) 0 +
      if j = k ∧ octet bytes k = b then w.val else 0 := by
  have loc := location bytes j k b hb
  unfold octet at loc
  simp only [octet,countStep,Array.getD_eq_getD_getElem?,Array.getElem?_modify,
    loc,Array.getElem?_eq_getElem live]
  exact chosen _ _ _

private theorem bucket_steps (bytes : ByteArray) (w : F) (a : Array ℕ)
    (k b : ℕ) (hb : b < 256) (live : 256*k+b < a.size) (n : ℕ) :
    ((List.range n).foldl (countStep bytes w) a).getD (256*k+b) 0 =
      a.getD (256*k+b) 0 + if k < n ∧ octet bytes k = b then w.val else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have h : 256*k+b < ((List.range n).foldl (countStep bytes w) a).size := by
      rw [steps_size]; exact live
    rw [step_value _ _ _ _ _ _ hb h, ih]
    split_ifs <;> omega

theorem histogram_size (seed : Digest64) (side : ℕ) (weights : Array F) (n : ℕ) :
    (histogram seed side weights n).size = 256*byteCount := by
  unfold histogram
  induction n with
  | zero => exact Array.size_replicate
  | succ n ih => rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      tally,steps_size,ih]

def countAt (seed : Digest64) (side i k : ℕ) := octet (signBytes seed side i) k

theorem histogram_bucket (seed : Digest64) (side : ℕ) (weights : Array F) (n k b : ℕ)
    (hk : k < byteCount) (hb : b < 256) :
    (histogram seed side weights n).getD (256*k+b) 0 =
      ∑ i ∈ Finset.range n, if countAt seed side i k = b then (weights.getD i 0).val else 0 := by
  have pos : 256*k+b < 256*byteCount := by omega
  induction n with
  | zero =>
    change (Array.replicate (256*byteCount) (0 : ℕ)).getD (256*k+b) 0 = _
    simp [Array.getD_eq_getD_getElem?,pos]
  | succ n ih =>
    have step : histogram seed side weights (n+1) =
        tally seed side weights (histogram seed side weights n) n := by
      rw [histogram,histogram,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have live : 256*k+b < (histogram seed side weights n).size := by
      rw [histogram_size]; exact pos
    rw [step,tally,bucket_steps _ _ _ _ _ hb live,ih,Finset.sum_range_succ]
    rw [if_congr (and_iff_right hk) rfl rfl]
    rfl

end Cryptix.CertiAkita.LinkKernel
