import CryptixProofs.CertiAkita.MarkedQuery

/-!
# Explicit reversible gates on a finite register

A primitive instruction names one or two basis labels. It swaps two
labels, mixes a distinct pair by a Hadamard, or applies the phase
±i at one label. All other amplitudes are left untouched. There is
no instruction for an arbitrary permutation, matrix or initial state.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter

open Cryptix.CertiFRI.Qrom
open scoped Classical

inductive Gate (S : Type) where
  | swap (a b : S)
  | mix (a b : S) (ne : a ≠ b)
  | phase (a : S) (adjoint : Bool)

namespace Gate

variable {S : Type}

def hadamard (a b : S) (ψ : QState S) (s : S) : ℂ :=
  if s = a then (ψ a + ψ b) / (Real.sqrt 2 : ℝ)
  else if s = b then (ψ a - ψ b) / (Real.sqrt 2 : ℝ)
  else ψ s

def turn (adjoint : Bool) : ℂ := if adjoint then -Complex.I else Complex.I

def run : Gate S → QState S → QState S
  | .swap a b => permUnitary (Equiv.swap a b)
  | .mix a b _ => hadamard a b
  | .phase a d => fun ψ s => if s = a then turn d * ψ s else ψ s

def inverse : Gate S → Gate S
  | .swap a b => .swap a b
  | .mix a b ne => .mix a b ne
  | .phase a d => .phase a (!d)

private theorem hadamard_twice (x y : ℂ) :
    let d := ((Real.sqrt 2 : ℝ) : ℂ)
    ((x+y)/d + (x-y)/d)/d = x ∧ ((x+y)/d - (x-y)/d)/d = y := by
  intro d
  have h : d^2 = 2 := by
    unfold d
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  rw [←add_div,←sub_div,div_div,div_div,←sq,h]
  constructor <;> ring

theorem reversible (g : Gate S) (ψ : QState S) : g.inverse.run (g.run ψ) = ψ := by
  funext s
  cases g with
  | swap a b => simp only [run,inverse,permUnitary,Equiv.symm_swap,Equiv.swap_apply_self]
  | mix a b ne =>
    by_cases ha : s = a
    · subst s
      simpa only [run,inverse,hadamard,ite_true,ite_eq_right ne.symm]
        using (hadamard_twice (ψ a) (ψ b)).1
    by_cases hb : s = b
    · subst s
      simpa only [run,inverse,hadamard,ite_true,ite_eq_right ne.symm]
        using (hadamard_twice (ψ a) (ψ b)).2
    simp only [run,inverse,hadamard,ite_eq_right ha,ite_eq_right hb]
  | phase a d =>
    by_cases e : s = a <;> cases d <;> simp [run,inverse,turn,e,←mul_assoc]

private theorem pair_norm (x y : ℂ) :
    ‖(x+y) / (Real.sqrt 2 : ℝ)‖^2 + ‖(x-y) / (Real.sqrt 2 : ℝ)‖^2 =
      ‖x‖^2 + ‖y‖^2 := by
  rw [norm_div,norm_div,div_pow,div_pow,←add_div,parallelogram_law_with_norm ℂ,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]
  ring

variable [Fintype S]

private theorem pair_decompose (a b : S) (ne : a ≠ b) (ψ : QState S) :
    sqNorm ψ = (‖ψ a‖^2 + ‖ψ b‖^2) +
      ∑ s ∈ (Finset.univ.erase a).erase b, ‖ψ s‖^2 := by
  have ha := Finset.mem_univ a
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ b⟩
  rw [sqNorm,←Finset.add_sum_erase _ _ ha,←Finset.add_sum_erase _ _ hb,add_assoc]

private theorem hadamard_unitary (a b : S) (ne : a ≠ b) : IsUnitary (hadamard a b) where
  map_add ψ φ := by
    funext s
    simp only [hadamard,Pi.add_apply]
    split_ifs <;> ring
  map_smul c ψ := by
    funext s
    simp only [hadamard,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  preserve_sqNorm ψ := by
    rw [pair_decompose a b ne,pair_decompose a b ne ψ]
    apply congrArg₂ (· + ·)
    · simpa only [hadamard,ite_true,ite_eq_right ne.symm] using pair_norm (ψ a) (ψ b)
    · refine Finset.sum_congr rfl fun s hs => ?_
      obtain ⟨hb,ha⟩ := Finset.mem_erase.mp hs
      rw [hadamard,ite_eq_right (Finset.mem_erase.mp ha).1,ite_eq_right hb]

theorem unitary (g : Gate S) : IsUnitary g.run := by
  cases g with
  | swap a b => exact isUnitary_permUnitary (Equiv.swap a b)
  | mix a b ne => exact hadamard_unitary a b ne
  | phase a d =>
    constructor
    · intro ψ φ
      funext s
      by_cases e : s = a <;> simp [run,e,mul_add]
    · intro c ψ
      funext s
      by_cases e : s = a <;> simp [run,e,mul_left_comm]
    · intro ψ
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases e : s = a <;> cases d <;> simp [run,e,turn]

end Gate

namespace Block

variable {S : Type}

def run (gs : List (Gate S)) (ψ : QState S) : QState S :=
  gs.foldl (fun state g => g.run state) ψ

def inverse (gs : List (Gate S)) := gs.reverse.map Gate.inverse

theorem append (gs hs : List (Gate S)) (ψ : QState S) :
    run (gs ++ hs) ψ = run hs (run gs ψ) := List.foldl_append

theorem reversible (gs : List (Gate S)) (ψ : QState S) :
    run (inverse gs) (run gs ψ) = ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    have eq : inverse (g :: gs) = inverse gs ++ [g.inverse] := by simp [inverse]
    rw [eq,append,show run (g :: gs) ψ = run gs (g.run ψ) from rfl,ih]
    exact g.reversible ψ

theorem unitary [Fintype S] (gs : List (Gate S)) : IsUnitary (run gs) := by
  induction gs with
  | nil => exact IsUnitary.id
  | cons g gs ih => exact ih.comp g.unitary

end Block
end Cryptix.CertiAkita.Meter
