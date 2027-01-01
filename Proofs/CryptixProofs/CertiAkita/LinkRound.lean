import CryptixProofs.CertiAkita.LinkCubeData
import Mathlib.Algebra.Polynomial.Roots

/-!
# The first correct successor of a false linked claim

The actual round transmits c₀ and c₂. Its omitted linear coefficient
is fixed by the preceding claim. If that claim is false, the claimed
and genuine partial sums can agree at at most two field elements.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkRound

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K)
open LinkCube (LowDegree cube)

structure Target where
  n : ℕ
  initial : F
  table : List K → K

structure Cursor where
  point : List K
  value : F

def beginAt (t : Target) : Cursor := ⟨[],t.initial⟩

def step (s : Cursor) (a b r : F) : Cursor :=
  ⟨s.point ++ [scalar r],BookSum.eval r (BookSum.standard s.value a [b])⟩

def Wrong (t : Target) (s : Cursor) (remaining : ℕ) :=
  scalar s.value ≠ cube t.table remaining s.point

def Hit (t : Target) (s : Cursor) (a b r : F) :=
  LowDegree t.n t.table ∧ ∃ j, s.point.length + (j+1) = t.n ∧
    Wrong t s (j+1) ∧ ¬Wrong t (step s a b r) j

theorem ends (s : Cursor) (a b : F) :
    BookSum.endpoints none (BookSum.polynomial (BookSum.standard s.value a [b])) =
      scalar s.value := (BookSum.linear_iff ..).mpr rfl

private theorem nonzero {t : Target} {s : Cursor} {j : ℕ}
    (a b : F) (wrong : Wrong t s (j+1)) (p : Polynomial K)
    (ev : ∀ r, p.eval r = cube t.table j (s.point ++ [r])) :
    BookSum.polynomial (BookSum.standard s.value a [b]) - p ≠ 0 := by
  intro h
  apply wrong
  rw [← ends s a b, sub_eq_zero.mp h, BookSum.endpoints, ev, ev, cube]

theorem hit_roots (t : Target) (s : Cursor) (a b : F) :
    ∃ z : Finset F, z.card ≤ 2 ∧ ∀ r, Hit t s a b r → r ∈ z := by
  classical
  by_cases has : ∃ r, Hit t s a b r
  · obtain ⟨_,good,j,len,wrong,_⟩ := has
    obtain ⟨p,degree,ev⟩ := good s.point j len
    let gap := BookSum.polynomial (BookSum.standard s.value a [b]) - p
    have ne : gap ≠ 0 := nonzero a b wrong p ev
    have deg : gap.natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((BookSum.degree_bound _).trans (by change 2 ≤ 2; exact le_rfl)) degree)
    let z : Finset F := Finset.univ.filter fun x => scalar x ∈ gap.roots.toFinset
    refine ⟨z,?_,?_⟩
    · refine (Finset.card_le_card_of_injOn scalar ?_ BookSum.scalar_injective.injOn).trans
        ((Multiset.toFinset_card_le gap.roots).trans ((Polynomial.card_roots' _).trans deg))
      exact fun x hx => (Finset.mem_filter.mp hx).2
    · rintro r ⟨_,j',he,_,correct⟩
      obtain rfl : j' = j := by omega
      have value := not_ne_iff.mp correct
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Multiset.mem_toFinset.mpr ?_⟩
      rw [Polynomial.mem_roots ne]
      change gap.eval (scalar r) = 0
      rw [show gap = _ - p from rfl,Polynomial.eval_sub,ev,← BookSum.evaluate]
      exact sub_eq_zero.mpr value
  · exact ⟨∅,by simp,fun r hit => False.elim (has ⟨r,hit⟩)⟩

end Cryptix.CertiAkita.LinkRound
