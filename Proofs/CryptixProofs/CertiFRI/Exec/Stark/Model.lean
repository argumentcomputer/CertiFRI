import CryptixProofs.CertiFRI.Exec.Setup
import CryptixProofs.CertiFRI.Theory.Stark.Check
import Cryptix.CertiFRI.Stark.Verifier

/-!
# The fields of the STARK verifier and their model

The STARK verifier (`Cryptix/CertiFRI/Stark/Verifier.lean`) uses more of its two
executable fields than the opening proof does: the coordinates of an extension
element in the basis of the extension, and the generator of every trace
domain. `StarkModel` extends `FieldModel` (`Exec/Setup.lean`) with what the
security proof needs of them.

## Contents

* `StarkModel F EF K`: the executable fields implement the field `K`, with
  * an extension structure `extData` (`Theory/Stark/Check.lean`) whose degree
    is the executable one, and whose coordinates and basis are what `toBasis`
    and `ofBasis` compute;
  * the generator of order `2 ^ k` a primitive root of that order, for every
    `k` up to the two-adicity, the generators being compatible (the square of
    the generator of order `2 ^ (k + 1)` is the generator of order `2 ^ k`);
  * a coset shift that is not zero.
* `StarkModel.gen`, `StarkModel.shift`: the generators and the shift, in `K`.
* `StarkModel.wellFormed`: the conditions `WellFormed` of the opening proof,
  for any shape whose first domain exists in the field.

## Assumptions

These are laws of the field implementation, to be proved of a concrete one.
They are proved for Goldilocks and its quadratic extension
(`P3/GoldilocksModel.lean`) and for BabyBear and its quartic extension
(`P3/BabyBearModel.lean`).
Linear independence of the basis is not among them: the proofs use only that
an element is the combination of the basis with its coordinates.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri

namespace ExtDataLeaf

variable {K : Type} [Field K] (E : ExtData K)

/-- The coordinates of an element, as an array of `E.d` elements. -/
def leafEnc (y : K) : Array K :=
  Array.ofFn (n := E.d) fun k => E.coord y k

/-- The combination of the basis with the given coordinates; missing coordinates
are zero. -/
def leafDec (a : Array K) : K :=
  ∑ k ∈ Finset.range E.d, a.getD k 0 * E.basis k

theorem leafEnc_size (y : K) : (leafEnc E y).size = E.d :=
  Array.size_ofFn

theorem leafDec_enc (y : K) : leafDec E (leafEnc E y) = y := by
  conv_rhs => rw [← E.sum_coord y]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [leafEnc, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left (Finset.mem_range.mp hk), Option.getD_some]

theorem leafDec_empty : leafDec E #[] = 0 := by
  simp [leafDec]

/-- The coordinates of `y` are the values of an array `c` of `E.d` entries when
each value is the coordinate of `y` at its position. -/
theorem leafEnc_eq {F : Type} {g : F → K} {c : Array F} {y : K} {d₀ : F} (hsize : c.size = E.d)
    (h : ∀ k < E.d, g (c.getD k d₀) = E.coord y k) :
    leafEnc E y = c.map g := by
  apply Array.ext
  · rw [leafEnc_size, Array.size_map, hsize]
  · intro k hk _
    rw [leafEnc_size] at hk
    simp only [leafEnc, Array.getElem_ofFn, Array.getElem_map]
    rw [← h k hk, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
      Option.getD_some]

end ExtDataLeaf

/-- The executable fields `F` and `EF` implement the field `K`, with the
extension structure and the two-adic structure the STARK verifier uses. -/
structure StarkModel (F EF K : Type) [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] extends FieldModel F EF K where
  /-- The degree, a basis and the coordinates of the extension. -/
  extData : ExtData K
  /-- The degree is the executable one. -/
  degree_eq : extData.d = ExtensionOps.degree (F := F) (EF := EF)
  /-- `toBasis` returns one coordinate per basis element. -/
  toBasis_size : ∀ x : EF, (ExtensionOps.toBasis (F := F) x).size = extData.d
  /-- `toBasis` computes the coordinates. -/
  toBasis : ∀ (x : EF) (k : ℕ), k < extData.d →
    base.toModel ((ExtensionOps.toBasis x).getD k 0) = extData.coord (ext.toModel x) k
  /-- `ofBasis` combines the basis with the given coordinates. -/
  ofBasis : ∀ a : Array F, a.size = extData.d →
    ext.toModel (ExtensionOps.ofBasis a) =
      ∑ k ∈ Finset.range extData.d, base.toModel (a.getD k 0) * extData.basis k
  /-- The generator of order `2 ^ k` is a primitive root of that order. -/
  generator : ∀ k ≤ TwoAdicOps.twoAdicity (F := F),
    IsPrimitiveRoot (base.toModel (TwoAdicOps.twoAdicGenerator k)) (2 ^ k)
  /-- The generators are compatible. -/
  generator_sq : ∀ k < TwoAdicOps.twoAdicity (F := F),
    base.toModel (TwoAdicOps.twoAdicGenerator (k + 1)) ^ 2 =
      base.toModel (TwoAdicOps.twoAdicGenerator k)
  /-- The coset shift is not zero. -/
  shift_ne : base.toModel TwoAdicOps.cosetShift ≠ 0

namespace StarkModel

variable {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K]
  (M : StarkModel F EF K)

/-- The generator of the subgroup of order `2 ^ k`, in `K`. -/
def gen (k : ℕ) : K := M.base.toModel (TwoAdicOps.twoAdicGenerator k)

/-- The coset shift, in `K`. -/
def shift : K := M.base.toModel TwoAdicOps.cosetShift

/-- The conditions of the opening proof on the two-adic structure, for a shape
whose first domain exists in the field. -/
theorem wellFormed (params : FriParams) (shape : ClaimShape)
    (h : logMaxHeight params.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)) :
    WellFormed M.toFieldModel params shape :=
  ⟨M.generator _ h, M.shift_ne⟩

end StarkModel

end Cryptix.CertiFRI.Exec.Stark
