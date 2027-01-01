import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quadratic ψ packing at stride n

The four blocks represent consecutive coefficient ranges of length n.
Residue i holds a low and a high extension slot. In the power basis
1,u with u² = 2, the two imaginary parts contribute with opposite signs
at block three. This is the degree-two specialization of
`akita-types/src/field_reduction.rs` at revision 3bb2915.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadTrace

abbrev E (F : Type*) [Field F] := QuadraticAlgebra F 2 0
abbrev Slots (F : Type*) [Field F] (n : ℕ) := Fin n → E F × E F
abbrev Packed (F : Type*) (n : ℕ) := Fin 4 → Fin n → F

variable {F : Type*} [Field F] {n : ℕ}

def psi (L : Slots F n) : Packed F n := fun k i =>
  match k.val with
  | 0 => (L i).1.re
  | 1 => (L i).1.im + (L i).2.im
  | 2 => (L i).2.re
  | _ => (L i).2.im - (L i).1.im

def decode (P : Packed F n) : Slots F n := fun i =>
  (⟨P 0 i,(P 1 i - P 3 i) / 2⟩,⟨P 2 i,(P 1 i + P 3 i) / 2⟩)

def dot (L R : Slots F n) : E F :=
  ∑ i, ((L i).1 * (R i).1 + (L i).2 * (R i).2)

def recover (P Q : Packed F n) : E F := dot (decode P) (decode Q)

theorem decode_psi (two : (2 : F) ≠ 0) (L : Slots F n) : decode (psi L) = L := by
  funext i
  apply Prod.ext
  · apply QuadraticAlgebra.ext
    · rfl
    · change ((L i).1.im + (L i).2.im - ((L i).2.im - (L i).1.im)) / 2 = (L i).1.im
      rw [div_eq_iff two]
      ring
  · apply QuadraticAlgebra.ext
    · rfl
    · change ((L i).1.im + (L i).2.im + ((L i).2.im - (L i).1.im)) / 2 = (L i).2.im
      rw [div_eq_iff two]
      ring

theorem psi_decode (two : (2 : F) ≠ 0) (P : Packed F n) : psi (decode P) = P := by
  funext k i
  fin_cases k
  · rfl
  · change (P 1 i - P 3 i) / 2 + (P 1 i + P 3 i) / 2 = P 1 i
    rw [← add_div,div_eq_iff two]
    ring
  · rfl
  · change (P 1 i + P 3 i) / 2 - (P 1 i - P 3 i) / 2 = P 3 i
    rw [← sub_div,div_eq_iff two]
    ring

def packing (two : (2 : F) ≠ 0) (n : ℕ) : Slots F n ≃ Packed F n where
  toFun := psi
  invFun := decode
  left_inv := decode_psi two
  right_inv := psi_decode two

theorem recover_psi (two : (2 : F) ≠ 0) (L R : Slots F n) :
    recover (psi L) (psi R) = dot L R := by
  rw [recover,decode_psi two,decode_psi two]

end Cryptix.CertiAkita.QuadTrace
