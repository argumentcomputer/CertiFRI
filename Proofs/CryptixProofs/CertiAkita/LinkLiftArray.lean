import CryptixProofs.CertiAkita.LinkLift
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Component-major wire order for all 635 signed diagonals

The component selects a contiguous run of 127 bit exponents. For a
correctly sized array every read is in bounds, and recovering the
two indices from each linear address is inverse to flattening.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkLift

def unflatten (xs : Array ℤ) : Diagonals :=
  fun k t => xs.getD (k.val * 127 + t.val) 0

private def entry (d : Diagonals) (i : Fin (5*127)) : ℤ :=
  d ⟨i.val / 127,by omega⟩ ⟨i.val % 127,by omega⟩

def flatten (d : Diagonals) : Array ℤ := Array.ofFn (entry d)

theorem flatten_size (d : Diagonals) : (flatten d).size = 5*127 := Array.size_ofFn

private theorem flatten_at (d : Diagonals) (i : Nat) (hi : i < (flatten d).size) :
    (flatten d)[i] = entry d ⟨i,by rwa [flatten_size] at hi⟩ :=
  Array.getElem_ofFn (f := entry d) hi

attribute [local irreducible] flatten

variable {xs : Array ℤ}

theorem unflatten_at (len : xs.size = 5*127) (k : Fin 5) (t : Fin 127) :
    unflatten xs k t = xs[k.val*127+t.val]'(by omega) :=
  (Array.getElem_eq_getD _).symm

theorem flatten_unflatten (len : xs.size = 5*127) :
    flatten (unflatten xs) = xs := by
  apply Array.ext ((flatten_size _).trans len.symm)
  intro i _ hi
  rw [flatten_at,entry,unflatten]
  have address : i / 127 * 127 + i % 127 = i := by omega
  simp only [address,Array.getElem_eq_getD (h := hi) 0]

theorem unflatten_flatten (d : Diagonals) : unflatten (flatten d) = d := by
  funext k t
  rw [unflatten_at (flatten_size d),flatten_at,entry]
  simp only [show (k.val * 127 + t.val) / 127 = k.val by omega,
    show (k.val * 127 + t.val) % 127 = t.val by omega]

theorem unflatten_injective {ys : Array ℤ} (lx : xs.size = 5*127) (ly : ys.size = 5*127)
    (same : unflatten xs = unflatten ys) : xs = ys :=
  (flatten_unflatten lx).symm.trans ((congrArg flatten same).trans (flatten_unflatten ly))

theorem bounded_iff (len : xs.size = 5*127) :
    Bounded (unflatten xs) ↔ ∀ x ∈ xs, x.natAbs ≤ cap := by
  constructor
  · intro ok x mem
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
    have atIndex := ok ⟨i / 127,by omega⟩ ⟨i % 127,by omega⟩
    change (xs.getD (i / 127 * 127 + i % 127) 0).natAbs ≤ cap at atIndex
    rw [show i / 127 * 127 + i % 127 = i by omega,← Array.getElem_eq_getD (h := hi)] at atIndex
    exact atIndex
  · intro ok k t
    rw [unflatten_at len]
    exact ok _ (Array.getElem_mem _)

theorem bounded_of_all (len : xs.size = 5*127)
    (ok : xs.all (fun x => decide (x.natAbs ≤ cap)) = true) :
    Bounded (unflatten xs) := by
  simp only [Array.all_eq_true_iff_forall_mem,decide_eq_true_eq] at ok
  exact (bounded_iff len).mpr ok

theorem bounded_of_list (len : xs.size = 5*127)
    (ok : xs.toList.all (fun x => decide (x.natAbs ≤ cap)) = true) :
    Bounded (unflatten xs) :=
  bounded_of_all len (by rwa [← Array.all_toList])

theorem evalAt_unflatten {R : Type*} [CommRing R] (xs : Array ℤ) (r s : R) :
    evalAt (unflatten xs) r s =
      ∑ i : Fin (5*127), (xs.getD i.val 0 : R) * r^(i.val % 127) * s^(i.val / 127) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 5) (n := 127)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
  have index : (finProdFinEquiv (k,t)).val = k.val * 127 + t.val := by
    change t.val + 127*k.val = _
    omega
  rw [unflatten,index,show (k.val*127+t.val)%127 = t.val by omega,
    show (k.val*127+t.val)/127 = k.val by omega]

end Cryptix.CertiAkita.LinkLift
