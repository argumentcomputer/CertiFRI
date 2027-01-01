import CryptixProofs.CertiAkita.LinkLiftAxisPoint
import CryptixProofs.CertiAkita.LinkLiftCell

/-!
# Twenty column openings at the original AIR point

The square table has the low axis first. The row and column addresses
below agree with concatenating the 20 length-2^m columns. No assumption
on the remaining cells is needed, because their second-axis weight is
zero. Every fp128 matrix defines a Goldilocks table by the same centered
map, even before it is known whether that table satisfies the AIR.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkAxis

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Cryptix.CertiWHIR.Exec.Hop4AirSound (eqPointBitWeight)
open LinkWire (Transcript)
open LinkLift (K weighted gold encodeCell)

variable {t : Transcript} {o : OuterAirTransparentResult}

def address (h : Domain t o) (c : Fin 20) (n : Row o) : Index t × Index t :=
  let split := (rowEquiv h).symm n
  (split.2,columnSlot h c split.1)

theorem column_address (h : Domain t o) (c : Fin 20) (n : Row o) :
    (address h c n).1.val + 2^(t.nv/2) * (address h c n).2.val =
      n.val + 2^o.zWhir.size * c.val := by
  obtain ⟨⟨u,i⟩,rfl⟩ := (rowEquiv h).surjective n
  simp only [address,Equiv.symm_apply_apply,row_index,column_index]
  rw [← h.rows]
  ring

def column (h : Domain t o) (X : Index t → Index t → K) (c : Fin 20) (n : Row o) : K :=
  X (address h c n).1 (address h c n).2

theorem column_at (h : Domain t o) (X : Index t → Index t → K)
    (c : Fin 20) (u : HiIndex t o) (i : Index t) :
    column h X c (rowEquiv h (u,i)) = X i (columnSlot h c u) := by
  simp only [column,address,Equiv.symm_apply_apply]

def columnValue (h : Domain t o) (X : Index t → Index t → K) (c : Fin 20) : Fp5Model :=
  ∑ n : Row o, gold (column h X c n) * eqPointBitWeight o.zWhir n.val

private theorem live_columns (h : Domain t o) (f : Index t → Fp5Model)
    (zero : ∀ j : Index t, 20 * span t o ≤ j.val → f j = 0) :
    (∑ j, f j) = ∑ c : Fin 20, ∑ u : HiIndex t o, f (columnSlot h c u) := by
  let pack := fun p : Fin 20 × HiIndex t o => columnSlot h p.1 p.2
  have inj : Function.Injective pack := by
    intro x y eq
    apply (finProdFinEquiv (m := 20) (n := span t o)).injective
    have same := congrArg Fin.val eq
    exact Fin.ext same
  have past (j : Index t) (miss : j ∉ Set.range pack) : f j = 0 := by
    apply zero
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨p,found⟩ := (finProdFinEquiv (m := 20) (n := span t o)).surjective ⟨j.val,lt⟩
    have same := congrArg Fin.val found
    exact miss ⟨p,Fin.ext same⟩
  have eq := Fintype.sum_of_injective pack inj (fun p => f (pack p)) f past (fun _ => rfl)
  rw [Fintype.sum_prod_type] at eq
  exact eq.symm

theorem weighted_by (h : Domain t o) (X : Index t → Index t → K)
    (axis : Index t → Fp5Model) (z : Fp5Model)
    (active : ∀ (c : Fin 20) (u : HiIndex t o), axis (columnSlot h c u) =
      eqPointBitWeight (o.zWhir.extract (t.nv/2) o.zWhir.size) u.val * z ^ c.val)
    (padding : ∀ j : Index t, 20 * span t o ≤ j.val → axis j = 0) :
    weighted X (low t o) axis = ∑ c : Fin 20, columnValue h X c * z ^ c.val := by
  let f := fun j => ∑ i, gold (X i j) * low t o i * axis j
  have zero (j : Index t) (past : 20 * span t o ≤ j.val) : f j = 0 := by
    simp only [f,padding j past,mul_zero,Finset.sum_const_zero]
  rw [weighted,Finset.sum_comm,live_columns h f zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [columnValue,← Equiv.sum_comp (rowEquiv h),Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [column_at h,active,row_weight h]
  simp only [mul_assoc]

theorem weighted_columns (h : Domain t o) (X : Index t → Index t → K) :
    weighted X (low t o) (high t o) =
      ∑ c : Fin 20, columnValue h X c * mixer t ^ c.val :=
  weighted_by h X (high t o) (mixer t) (column_weight h) (fun j => high_padding j)

def decodeCell (x : K) : GoldilocksField := ((4*x).valMinAbs : GoldilocksField) / 4

theorem decode_model (x : K) : Fp5Model.embedHom (decodeCell x) = gold x := by
  rw [decodeCell,map_div₀,map_intCast,map_ofNat,gold]

theorem decode_encode (x : GoldilocksField) : decodeCell (encodeCell x) = x := by
  apply Fp5Model.embedHom_injective
  rw [decode_model,LinkLift.gold_encodeCell]

def opening (o : OuterAirTransparentResult) (xs : Row o → GoldilocksField) : Fp5Model :=
  ∑ n : Row o, Fp5Model.embedHom (xs n) * eqPointBitWeight o.zWhir n.val

theorem decoded_opening (h : Domain t o) (X : Index t → Index t → K) (c : Fin 20) :
    columnValue h X c = opening o (decodeCell ∘ column h X c) := by
  simp only [columnValue,opening,Function.comp_apply,decode_model]

theorem honest_opening (h : Domain t o) (X : Index t → Index t → K)
    (c : Fin 20) (xs : Row o → GoldilocksField)
    (honest : ∀ n, column h X c n = encodeCell (xs n)) :
    columnValue h X c = opening o xs := by
  simp only [columnValue,opening,honest,LinkLift.gold_encodeCell]

end Cryptix.CertiAkita.LinkAxis
