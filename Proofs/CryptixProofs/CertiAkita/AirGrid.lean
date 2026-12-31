import Cryptix.CertiAkita.AirDisclosure
import CryptixProofs.CertiAkita.AirGates
import CryptixProofs.CertiAkita.AirWeights

/-!
# From the disclosed grid to native Goldilocks rows

The 16-bit bound covers every transmitted scalar. The gate equations
constrain the four overflow flags as well as the two product limbs.
Checking the last two columns separately lets us recover the entire
encoded grid, including every auxiliary cell and the zero padding.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGoldilocks

private theorem grid_gate (rs : Vector Row 512) (i : Fin 512) (j : ℕ) (hj : j < 14) :
    gateColumn (asTrace (grid rs)) j i.val =
      (gates (values (rs.get i)))[j]'(by rwa [gates_length]) := by
  have same : gates (fun k => asTrace (grid rs) k i.val) = gates (values (rs.get i)) :=
    gates_congr fun k hk => trace_grid rs k i.val hk i.isLt
  rw [gateColumn, same, List.getElem?_eq_getElem (by rwa [gates_length])]
  rfl

theorem gates_grid (rs : Vector Row 512)
    (honest : ∀ i, ∃ x y, rs.get i = witness x y) : GatesOK 9 (asTrace (grid rs)) := by
  intro j hj i hi
  let k : Fin 512 := ⟨i,hi⟩
  have zero := ((OuterAir.native_iff _).mpr (honest k)).2
  exact (grid_gate rs k j hj).trans (zero _ (List.getElem_mem _))

private theorem grid_ranges (rs : Vector Row 512) (small : Disclosure.Small (grid rs))
    (i : Fin 512) : ranges (values (rs.get i)) := by
  intro j hj
  have hi : j*512+i.val < 16384 := by omega
  refine ⟨(grid rs).get ⟨_,hi⟩, ?_, decide_eq_true (small ⟨_,hi⟩)⟩
  rw [← trace_grid rs j i.val (by omega) i.isLt, asTrace, Vector.getElem?_toArray,
    Vector.getElem?_eq_getElem hi, Option.getD_some]
  rfl

/-- Decode each group of 32 columns at a Boolean row. The first 26
are range-checked, the next four are constrained flags, and the final
two are checked by `padded`. No previously supplied rows are assumed. -/
theorem grid_native (g : Grid) (small : Disclosure.Small g) (pad : padded g = true)
    (ok : GatesOK 9 (asTrace g)) :
    ∃ rs : Vector Row 512, g = grid rs ∧ ∀ i, ∃ x y, rs.get i = witness x y := by
  let rs := unpackGrid g
  have eq : g = grid rs := (grid_unpack g pad).symm
  refine ⟨rs, eq, fun i => ?_⟩
  rw [eq] at small ok
  apply (OuterAir.native_iff _).mp
  refine ⟨grid_ranges rs small i, ?_⟩
  rw [List.forall_mem_iff_getElem]
  intro j hj
  have lt := hj.trans_eq (gates_length _)
  exact (grid_gate rs i j lt).symm.trans (ok j lt i.val i.isLt)

private theorem flag_small (w : Word) (ok : w.check = true) : inRange w.overflow = true := by
  have gates := (Bool.and_eq_true_iff.mp ok).2
  have bit : w.overflow * (w.overflow - 1) = 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp gates _ List.mem_cons_self)
  rcases Fp128.mul_eq_zero _ _ bit with lo | hi
  · rw [lo]
    rfl
  · have one : w.overflow = 1 := by grind only
    rw [one]
    rfl

private theorem cells_small (r : Row) (honest : ∃ x y, r = witness x y) :
    (cells r).all inRange = true := by
  have ok := (OuterGoldilocks.native_iff r).mpr honest
  have bound := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨hx,hy,ha,hb,_⟩ := (Row.check_iff r).mp ok
  rw [cells, List.all_append, bound]
  simp only [List.all_cons, flag_small _ hx, flag_small _ hy, flag_small _ ha, flag_small _ hb]
  rfl

private theorem all_small (g : Grid)
    (h : ∀ j i, j < 32 → i < 512 → inRange (g.toArray[j*512+i]?.getD 0) = true) :
    Disclosure.Small g := by
  intro k
  have valid := h (k.val/512) (k.val%512) (by omega) (by omega)
  rw [show k.val/512*512+k.val%512 = k.val by omega,
    Vector.getElem?_toArray, Vector.getElem?_eq_getElem k.isLt,
    Option.getD_some, inRange] at valid
  exact of_decide_eq_true valid

/-- The 16-bit disclosure suffices for all columns of an honest trace. -/
theorem grid_small (rs : Vector Row 512) (honest : ∀ i, ∃ x y, rs.get i = witness x y) :
    Disclosure.Small (grid rs) := by
  apply all_small
  intro j i hj hi
  have h : j < (cells (rs.get ⟨i,hi⟩)).length := by rwa [cells_length]
  rw [grid_cell rs j i hj hi, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.all_eq_true.mp (cells_small _ (honest ⟨i,hi⟩)) _ (List.getElem_mem h)

theorem grid_native_iff (g : Grid) :
    Disclosure.Small g ∧ padded g = true ∧ GatesOK 9 (asTrace g) ↔
      ∃ rs : Vector Row 512, g = grid rs ∧ ∀ i, ∃ x y, rs.get i = witness x y := by
  constructor
  · rintro ⟨small, pad, ok⟩
    exact grid_native g small pad ok
  · rintro ⟨rs, rfl, honest⟩
    exact ⟨grid_small rs honest, padded_grid rs, gates_grid rs honest⟩

end Cryptix.CertiAkita.OuterAir
