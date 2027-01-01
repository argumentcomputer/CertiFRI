import Cryptix.CertiAkita.BookOracleCompression
import CryptixProofs.CertiAkita.BookOracleTensor

/-!
# Field model of the F/H map coefficients

The map contribution is a bilinear sum over every setup column and
witness monomial. A lifted product has exponent i+j. An exponent
at least d in the reduced product contributes minus X^(i+j-d).
The source and quotient contributions are both subtracted.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookOracle.Model

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_one scalar_add scalar_sub scalar_mul)
open BookRhs (basis scalar_weight)

def window (a : K) (r : Array F) (bits : ℕ) : K :=
  series (2^bits) (fun i => basis (low r bits) i * a^i)

theorem scalar_alphaWindow (alpha : F) (r : Array F) (bits : ℕ) :
    scalar (alphaWindow alpha r bits) = window (scalar alpha) r bits := by
  simp only [alphaWindow,window]
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_weight,scalar_pow]

def product (lifted : Bool) (a : K) (d i j : ℕ) : K :=
  if lifted || decide (i+j < d) then a^(i+j) else -(a^(i+j-d))

theorem scalar_neg (x : F) : scalar (-x) = -scalar x := rfl

theorem scalar_monomial (lifted : Bool) (alpha : F) (d i j : ℕ) :
    scalar (monomial lifted alpha d i j) = product lifted (scalar alpha) d i j := by
  unfold monomial product
  split
  · exact scalar_pow ..
  · rw [scalar_neg,scalar_pow]

def shift (lifted : Bool) (a : K) (bits : ℕ) (r : Array F) (i : ℕ) : K :=
  series (2^bits) (fun j => basis (low r bits) j * product lifted a (2^bits) i j)

theorem scalar_kernel (lifted : Bool) (alpha : F) (bits : ℕ) (r : Array F)
    (i : ℕ) (hi : i < 2^bits) :
    scalar ((kernel lifted alpha bits r).getD i 0) =
      shift lifted (scalar alpha) bits r i := by
  simp only [kernel,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,
    Option.getD_some,shift]
  apply scalar_series
  intro j _
  rw [scalar_mul,scalar_weight,scalar_monomial]

def matrix (setup : Setup) (lifted : Bool) (a : K) (r : Array F) (s : Span) : K :=
  let d := 2^s.bits
  series (s.len/d) (fun i => basis (high r s.bits) (s.start/d+i) *
    series d (fun j => scalar (setup.toArray.getD (i*d+j) 0) * shift lifted a s.bits r j))

theorem scalar_mapWeight (setup : Setup) (lifted : Bool) (alpha : F)
    (r : Array F) (s : Span) :
    scalar (mapWeight setup lifted alpha r s) = matrix setup lifted (scalar alpha) r s := by
  simp only [mapWeight,matrix]
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_weight]
  apply congrArg (basis (high r s.bits) (s.start / 2^s.bits + i) * ·)
  apply scalar_series
  intro j hj
  rw [scalar_mul,scalar_kernel _ _ _ _ _ hj]

def source (a : K) (tau r : Array F) (s : Span) : K :=
  let first := s.start / (2^s.sourceBits)
  window a r s.sourceBits * series s.sourceRows (fun i =>
    basis tau (s.sourceRow+i) *
      series 128 (fun bit =>
        (2 : K)^bit * basis (high r s.sourceBits) (first + bit*s.sourceRows + i)))

theorem scalar_two : scalar 2 = 2 := rfl

theorem scalar_recompose (alpha : F) (tau r : Array F) (s : Span) :
    scalar (recompose alpha tau r s) = source (scalar alpha) tau r s := by
  simp only [recompose,source,scalar_mul,scalar_alphaWindow]
  apply congrArg (window (scalar alpha) r s.sourceBits * ·)
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_weight]
  apply congrArg (basis tau (s.sourceRow+i) * ·)
  apply scalar_series
  intro bit _
  rw [scalar_mul,scalar_weight,scalar_pow,scalar_two]

def modulus (p : Plan) (a : K) (r : Array F) (s : Span) : K :=
  let d := 2^s.bits
  (a^d+1) * window a r s.bits *
    powers (high r s.bits) (s.quotient/d) p.quotientDepth p.level.basis

theorem scalar_quotient (p : Plan) (alpha : F) (r : Array F) (s : Span) :
    scalar (quotient p alpha r s) = modulus p (scalar alpha) r s := by
  simp only [quotient,modulus,scalar_mul,scalar_add,scalar_one,scalar_pow,
    scalar_alphaWindow,scalar_digits]

def row (p : Plan) (setup : Setup) (a : K) (tau r : Array F) (s : Span) : K :=
  basis tau s.row * (matrix setup p.level.packing a r s - modulus p a r s) - source a tau r s

theorem scalar_layer (p : Plan) (setup : Setup) (alpha : F)
    (tau r : Array F) (s : Span) :
    scalar (layer p setup alpha tau r s) = row p setup (scalar alpha) tau r s := by
  simp only [layer,row,scalar_sub,scalar_mul,scalar_weight,scalar_mapWeight,
    scalar_quotient,scalar_recompose]

theorem scalar_compressionWeight (p : Plan) (setup : Setup) (alpha : F) (tau r : Array F) :
    scalar (compressionWeight p setup alpha tau r) =
      (p.spans.map (row p setup (scalar alpha) tau r)).sum := by
  rw [compressionWeight,scalar_sum,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun s _ => scalar_layer p setup alpha tau r s)

theorem scalar_binaryWeight (p : Plan) (u r : Array F) :
    scalar (binaryWeight p u r) = (p.spans.map (fun s => support u r s.start s.len)).sum := by
  rw [binaryWeight,scalar_sum,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun s _ => scalar_restricted u r s.start s.len)

end Cryptix.CertiAkita.BookOracle.Model
