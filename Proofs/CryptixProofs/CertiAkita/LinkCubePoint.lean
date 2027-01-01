import CryptixProofs.CertiAkita.LinkCubeShapeData

/-!
# Matrix addresses and the parsed endpoint

Both admitted arities are even. Splitting the point at half its
length separates the low and high Boolean address bits exactly.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCube

open BookSum (K)
open Fp128.Ext (scalar)
open LinkCombined (Matrix lowPoint highPoint lowBasis highBasis)
open LinkWire (Transcript)
open LinkAxis (Index)

variable {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript}

theorem address_shape (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32) (i j : Index t) :
    address t i j < 2^t.nv := by
  have arity : t.nv / 2 + t.nv / 2 = t.nv := by omega
  have mul := Nat.mul_le_mul_left (2^(t.nv/2)) j.isLt
  rw [Nat.mul_succ,← Nat.pow_add,arity] at mul
  rw [address,Nat.add_comm]
  exact (Nat.add_lt_add_left i.isLt _).trans_le mul

theorem address_lt (h : LinkWire.Receipt nv ctx root air wire t) (i j : Index t) :
    address t i j < 2^t.nv :=
  address_shape t (selected h) i j

theorem address_iff (i j a b : Index t) :
    address t i j = address t a b ↔ i = a ∧ j = b := by
  constructor
  · intro h
    have same : (j,i) = (b,a) :=
      (finProdFinEquiv (m := 2^(t.nv/2)) (n := 2^(t.nv/2))).injective (Fin.ext h)
    exact ⟨congrArg Prod.snd same,congrArg Prod.fst same⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem basis_shape (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32)
    (size : t.point.size = t.nv) (i j : Index t) :
    basis (t.point.toList.map scalar) (address t i j) = lowBasis t i * highBasis t j := by
  have cut : lowPoint t ++ highPoint t = t.point := by
    rw [lowPoint,highPoint,Array.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
      Nat.max_eq_right (by omega : t.nv/2 ≤ t.nv),← size,Array.extract_size]
  have len : ((lowPoint t).toList.map scalar).length = t.nv/2 := by
    rw [List.length_map,Array.length_toList,(point_sizes_shape t sel size).1]
  rw [← cut,Array.toList_append,List.map_append,basis_append,
    ← basis_mod ((lowPoint t).toList.map scalar) (address t i j),len,address,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt i.isLt,Nat.zero_add,
    basis_cast,basis_cast]
  rfl

theorem basis_point (h : LinkWire.Receipt nv ctx root air wire t) (i j : Index t) :
    basis (t.point.toList.map scalar) (address t i j) = lowBasis t i * highBasis t j :=
  basis_shape t (selected h) (point_length h) i j

theorem evaluate_shape (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32)
    (size : t.point.size = t.nv) (X : Matrix t) :
    evaluate X (t.point.toList.map scalar) = LinkCombined.mle t X := by
  simp only [evaluate,LinkCombined.mle,basis_shape t sel size]

theorem evaluate_point (h : LinkWire.Receipt nv ctx root air wire t) (X : Matrix t) :
    evaluate X (t.point.toList.map scalar) = LinkCombined.mle t X :=
  evaluate_shape t (selected h) (point_length h) X

theorem point_shape (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32)
    (size : t.point.size = t.nv) (X Y : Matrix t) :
    product X Y (t.point.toList.map scalar) = LinkCombined.mle t X * LinkCombined.mle t Y := by
  rw [product,evaluate_shape t sel size,evaluate_shape t sel size]

theorem at_point (h : LinkWire.Receipt nv ctx root air wire t) (X Y : Matrix t) :
    product X Y (t.point.toList.map scalar) = LinkCombined.mle t X * LinkCombined.mle t Y :=
  point_shape t (selected h) (point_length h) X Y

end Cryptix.CertiAkita.LinkCube
