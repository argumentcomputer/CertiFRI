import Cryptix.CertiAkita.AirGates

/-!
# Column-major layout of the 512-row multiplication trace

Rows vary in the low nine bits, columns in the next five. Each column
holds canonical base-field values. The last two columns must be zero.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGoldilocks

abbrev Grid := Vector F 16384

def asTrace (g : Grid) : Trace :=
  fun j i => Ext.embed (g.toArray[j*512+i]?.getD 0)

def grid (rs : Vector Row 512) : Grid :=
  Vector.ofFn fun k =>
    let r := rs[k.val % 512]'(Nat.mod_lt _ (by decide))
    (cells r)[k.val / 512]?.getD 0

def padded (g : Grid) : Bool :=
  (List.range 512).all fun i =>
    g.toArray[30*512+i]?.getD 0 == 0 && g.toArray[31*512+i]?.getD 0 == 0

theorem padded_iff (g : Grid) :
    padded g = true ↔ ∀ i < 512,
      g.toArray[30*512+i]?.getD 0 = 0 ∧ g.toArray[31*512+i]?.getD 0 = 0 := by
  simp only [padded, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]

/-- Unfolding the packed address yields exactly the original scalar.
Outside the grid both lookups give the zero extension. -/
theorem packed_trace (g : Grid) (i : Nat) :
    packed 9 (asTrace g) i = Ext.embed (g.toArray[i]?.getD 0) := by
  unfold packed asTrace
  rw [show i / 2^9 * 512 + i % 2^9 = i by omega]

theorem grid_cell (rs : Vector Row 512) (j i : Nat) (hj : j < 32) (hi : i < 512) :
    (grid rs).toArray[j*512+i]?.getD 0 = (cells (rs.get ⟨i,hi⟩))[j]?.getD 0 := by
  have h : j*512+i < 16384 := by omega
  rw [Vector.getElem?_toArray, Vector.getElem?_eq_getElem h, Option.getD_some]
  simp only [grid, Vector.getElem_ofFn, show (j*512+i) % 512 = i by omega,
    show (j*512+i) / 512 = j by omega]
  rfl

theorem trace_grid (rs : Vector Row 512) (j i : Nat) (hj : j < 32) (hi : i < 512) :
    asTrace (grid rs) j i = values (rs.get ⟨i,hi⟩) j :=
  congrArg Ext.embed (grid_cell rs j i hj hi)

theorem padded_grid (rs : Vector Row 512) : padded (grid rs) = true := by
  rw [padded_iff]
  intro i hi
  rw [grid_cell rs 30 i (by decide) hi, grid_cell rs 31 i (by decide) hi]
  constructor <;> rfl

/-- Reassemble the low and high 32-bit limbs, the incremented high limb
and the overflow flag of each of the four words. -/
def unpackRow (v : Nat → F) : Row :=
  let limb := fun i => Limb.mk (v i) (v (i+1))
  let word := fun i flag => Word.mk (limb i) (limb (i+2)) (limb (i+4)) (v flag)
  ⟨word 0 26, word 6 27, word 12 28, word 18 29, limb 24⟩

def unpackGrid (g : Grid) : Vector Row 512 :=
  Vector.ofFn fun i => unpackRow (fun j => g.toArray[j*512+i.val]?.getD 0)

theorem cells_unpack (v : Nat → F) :
    cells (unpackRow v) = (List.range 30).map v ++ [0,0] := by rfl

private theorem get_ofFn {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  rw [Vector.getElem_ofFn]

/-- The padding check accounts for exactly the two columns omitted by
the native row type. All 16,384 input cells are recovered. -/
theorem grid_unpack (g : Grid) (pad : padded g = true) : grid (unpackGrid g) = g := by
  have eq (j i : Nat) (hj : j < 32) (hi : i < 512) :
      (grid (unpackGrid g)).toArray[j*512+i]?.getD 0 = g.toArray[j*512+i]?.getD 0 := by
    rw [grid_cell _ j i hj hi, unpackGrid, get_ofFn, cells_unpack]
    by_cases live : j < 30
    · rw [List.getElem?_append_left (by simpa using live), List.getElem?_map,
        List.getElem?_range live]
      rfl
    · have h := (padded_iff g).mp pad i hi
      rcases show j = 30 ∨ j = 31 by omega with rfl | rfl
      · exact h.1.symm
      · exact h.2.symm
  apply Vector.ext
  intro k hk
  have h := eq (k/512) (k%512) (by omega) (by omega)
  rw [show k/512*512+k%512 = k by omega, Vector.getElem?_toArray, Vector.getElem?_toArray,
    Vector.getElem?_eq_getElem hk, Vector.getElem?_eq_getElem hk, Option.getD_some,
    Option.getD_some] at h
  exact h

end Cryptix.CertiAkita.OuterAir
