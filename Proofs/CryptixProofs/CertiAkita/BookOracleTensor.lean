import Cryptix.CertiAkita.BookOracleTensor
import CryptixProofs.CertiAkita.BookRhsField
import CryptixProofs.CertiAkita.BookSumLeaf

/-!
# Field interpretation of the Stage 2 tensor weights

A high-lane equality sum is paired with the multilinear equality on
the common coefficient axes. This preserves the joint restriction
when the Boolean support does not fill the witness domain.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookOracle.Model

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_nat scalar_zero scalar_one scalar_add scalar_sub scalar_mul)
open BookRhs (basis scalar_weight)

def series (n : ℕ) (f : ℕ → K) := ((List.range n).map f).sum

theorem scalar_sum (xs : List F) : scalar xs.sum = (xs.map scalar).sum := by
  induction xs with
  | nil => exact scalar_zero
  | cons x xs ih =>
    rw [List.sum_cons,scalar_add,ih,List.map_cons,List.sum_cons]

theorem scalar_series (n : ℕ) (f : ℕ → F) (g : ℕ → K)
    (h : ∀ i, i < n → scalar (f i) = g i) :
    scalar (BookOracle.sum n f) = series n g := by
  rw [BookOracle.sum,series,scalar_sum,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))

theorem scalar_pow (x : F) (n : ℕ) : scalar (x ^ n) = scalar x ^ n := by
  induction n with
  | zero => rw [Fin.pow_zero,scalar_one,pow_zero]
  | succ n ih => rw [Fin.pow_succ,scalar_mul,ih,pow_succ]

def overlap (p r : Array F) : K := BookSum.eqMle (p.toList.map scalar) (r.toList.map scalar)

theorem scalar_eq (p r : Array F) : scalar (BookOracle.eq p r) = overlap p r :=
  BookSum.equality_scalar _ _

def support (p r : Array F) (start len : ℕ) : K :=
  overlap (low p 4) (low r 4) *
    series (len / 16) (fun i =>
      basis (high p 4) (start/16+i) * basis (high r 4) (start/16+i))

theorem scalar_restricted (p r : Array F) (start len : ℕ) :
    scalar (restricted p r start len) = support p r start len := by
  simp only [restricted,support,scalar_mul,scalar_eq]
  apply congrArg (overlap (low p 4) (low r 4) * ·)
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_weight,scalar_weight]

def powers (point : Array F) (start count radix : ℕ) : K :=
  series count (fun i => (radix : K)^i * basis point (start+i))

theorem scalar_digits (point : Array F) (start count radix : ℕ) :
    scalar (digits point start count radix) = powers point start count radix := by
  unfold digits powers
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_pow,scalar_nat,scalar_weight]

def response (p r : Array F) (eta : K) (rows depth radix : ℕ) : K :=
  eta * overlap (low p 6) (low r 6) *
    series rows (fun i => basis (high p 6) i * powers (high r 6) (i*depth) depth radix)

theorem scalar_physical (p r : Array F) (eta : F) (rows depth radix : ℕ) :
    scalar (physical p r eta rows depth radix) = response p r (scalar eta) rows depth radix := by
  simp only [physical,response,scalar_mul,scalar_eq]
  apply congrArg (scalar eta * overlap (low p 6) (low r 6) * ·)
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_weight,scalar_digits]

def opening (input r : Array F) (pos blocks depth count radix : ℕ) : K :=
  overlap (low input 6) (low r 6) *
    series blocks (fun i => basis (high input (6+pos)) i *
      powers (high r 6) (2^pos*depth+i*count) count radix)

theorem scalar_trace (input r : Array F) (pos blocks depth count radix : ℕ) :
    scalar (BookOracle.trace input r pos blocks depth count radix) =
      opening input r pos blocks depth count radix := by
  simp only [BookOracle.trace,opening,scalar_mul,scalar_eq]
  apply congrArg (overlap (low input 6) (low r 6) * ·)
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_weight,scalar_digits]

end Cryptix.CertiAkita.BookOracle.Model
