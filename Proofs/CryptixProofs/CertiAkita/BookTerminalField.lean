import CryptixProofs.CertiAkita.BookTerminalReceipt
import CryptixProofs.CertiAkita.BookMatrixField
import CryptixProofs.CertiAkita.BookRhsField

/-!
# The completed terminal equations in the prime field

The public point is ordered by coefficient, position, then block.
The middle eight coordinates interpolate the 256 positions of the
signed response. Six high-coordinate weights select the six live blocks
of the final trace. The two unused high addresses have zero data.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookTerminal

open BookSparse (Challenge)
open BookRhs (basis scalar_weight)
open BookSum (K scalar_mul)
open Fp128 (F)
open Fp128.Ext (scalar)

def ringSum (cs : Array Challenge) (v : Array F) (width row : Nat) (k : Fin 64) : K :=
  ∑ i : Fin 6, scalar (term cs v width row i.val k)

def positionValue (point : Array F) (z : Vector Int 16384) (k : Fin 64) : K :=
  ∑ i : Fin 256, basis (point.extract 6 14) i.val *
    (z.get ⟨i.val*64+k.val,by omega⟩ : K)

def traceValue (point : Array F) (es : Vector F 384) : K :=
  ∑ i : Fin 6, basis (point.extract 14 17) i.val *
    ∑ j : Fin 64, scalar (es.get ⟨i.val*64+j.val,by omega⟩) *
      basis (point.extract 0 6) j.val

private theorem scalar_total (n : Nat) (f : Nat → F) :
    scalar (Poly.sum n f) = ∑ i : Fin n, scalar (f i.val) := by
  induction n with
  | zero => rw [Poly.sum,Finset.univ_eq_empty,Finset.sum_empty,BookSum.scalar_zero]
  | succ n ih =>
    rw [Poly.sum,BookSum.scalar_add,ih,Fin.sum_univ_castSucc]
    rfl

theorem folded_eq (cs : Array Challenge) (v : Array F) (width row : Nat) (k : Fin 64) :
    scalar (folded cs v width row k) = ringSum cs v width row k :=
  scalar_total 6 (fun i => term cs v width row i k)

private theorem table_at {n : Nat} (f : Fin n → F) (i : Fin n) :
    (BookRing.table n f).getD i.val 0 = f i := by
  simp only [BookRing.table,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left i.isLt,Option.getD_some]

theorem position_field (point : Array F) (z : Array Int) (len : z.size = 16384) (k : Fin 64) :
    scalar (BookRing.poly 64 (position point z) k) = positionValue point ⟨z,len⟩ k := by
  simp only [position]
  rw [BookRing.table,poly_ofFn,scalar_total,positionValue]
  refine Finset.sum_congr rfl fun i _ => ?_
  have live : i.val*64 + k.val < z.size := by omega
  rw [scalar_mul,table_at,scalar_weight,BookMatrix.centered_eq,
    ← Array.getElem_eq_getD (h := live)]
  rfl

theorem trace_field (point es : Array F) (len : es.size = 384) :
    scalar (trace point es) = traceValue point ⟨es,len⟩ := by
  simp only [trace]
  rw [scalar_total,traceValue]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scalar_mul,scalar_weight,scalar_total]
  apply congrArg (basis (point.extract 14 17) i.val * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  have live : i.val*64 + j.val < es.size := by omega
  rw [scalar_mul,table_at,scalar_weight,← Array.getElem_eq_getD (h := live)]
  rfl

variable {v : Book.Terminal} {cs : Array Challenge} {last : Last}

theorem Receipt.dimensions (h : Receipt v cs last) :
    (v.data.e ++ last.e).size = 384 ∧ (v.data.t ++ last.t).size = 1536 ∧
    (v.input.point.extract 0 6).size = 6 ∧ (v.input.point.extract 6 14).size = 8 ∧
    (v.input.point.extract 14 17).size = 3 := by
  simp only [Array.size_append,Array.size_extract,h.sentE,h.sentT,h.eSize,h.tSize,h.point]
  decide

theorem Receipt.position_eq (h : Receipt v cs last) (k : Fin 64) :
    ringSum cs (v.data.e ++ last.e) 1 0 k =
      positionValue v.input.point ⟨v.data.z,h.zSize⟩ k := by
  rw [← folded_eq,h.evaluation,position_field _ _ h.zSize]

theorem Receipt.trace_eq (h : Receipt v cs last) :
    traceValue v.input.point ⟨v.data.e ++ last.e,h.dimensions.1⟩ = scalar v.input.value := by
  rw [← trace_field,h.opening]

theorem Receipt.matrix_eq (h : Receipt v cs last) :
    ∃ s, Fp128.setup? Fp128.seed = some s ∧ last.matrix.size = 256 ∧
      ∀ (i : Fin 4) (k : Fin 64), ringSum cs (v.data.t ++ last.t) 4 i.val k =
        BookMatrix.coefficient s ⟨v.data.z,h.zSize⟩ i k := by
  obtain ⟨_,s,setup,len,product⟩ := BookMatrix.mul?_correct h.image
  refine ⟨s,setup,len,?_⟩
  intro i k
  have eq := product i k
  have inside : i.val*64+k.val < last.matrix.size := by omega
  have live : k.val < (last.matrix.extract (i.val*64) (i.val*64+64)).size := by
    rw [Array.size_extract]
    omega
  rw [Array.getElem?_eq_getElem inside,Option.map_some] at eq
  rw [← folded_eq,h.matrix,ring,BookRing.poly,← Array.getElem_eq_getD (h := live),
    Array.getElem_extract]
  exact Option.some.inj eq

end Cryptix.CertiAkita.BookTerminal
