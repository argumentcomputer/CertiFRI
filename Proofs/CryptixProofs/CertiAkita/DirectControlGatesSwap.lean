import CryptixProofs.CertiAkita.MeterGates

/-!
# Synthesizing a finite basis permutation by addressed swaps

Visit the labels in order. If the next label is moved, exchange it
with its current preimage. The residual permutation fixes this label
and every earlier one. Each visited label therefore costs at most one
swap. A concrete list and equality test suffice for permutationOn.
-/

namespace Cryptix.CertiAkita.Direct.Control

open Meter
open Cryptix.CertiFRI.Qrom (QState permUnitary permUnitary_comp)

variable {S : Type}

section
variable [DecidableEq S]

def permutationOn : List S → Equiv.Perm S → List (Gate S)
  | [], _ => []
  | a :: tail, e =>
    if e a = a then permutationOn tail e
    else .swap a (e.symm a) :: permutationOn tail ((Equiv.swap a (e.symm a)).trans e)

theorem permutationOn_length (order : List S) (e : Equiv.Perm S) :
    (permutationOn order e).length ≤ order.length := by
  induction order generalizing e with
  | nil => exact le_rfl
  | cons a tail ih =>
    rw [permutationOn,List.length_cons]
    split
    · exact (ih e).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih _)

private theorem swap_run (a b : S) (ψ : QState S) :
    (Gate.swap a b).run ψ = permUnitary (Equiv.swap a b) ψ := by
  funext t
  simp only [Gate.run,permUnitary,Equiv.symm_swap,Equiv.swap_apply_def]
  split_ifs <;> rfl

private theorem fix_tail (a : S) (tail : List S) (e : Equiv.Perm S)
    (fixed : ∀ x, x ∉ a :: tail → e x = x) :
    ∀ x, x ∉ tail → ((Equiv.swap a (e.symm a)).trans e) x = x := by
  intro x absent
  by_cases here : x = a
  · rw [here,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]
  have old := fixed x (by simp [here,absent])
  have other : x ≠ e.symm a := by
    intro eq
    have moved : e x = a := eq ▸ e.apply_symm_apply a
    exact here (old.symm.trans moved)
  rw [Equiv.trans_apply,Equiv.swap_apply_def,ite_eq_right here,ite_eq_right other,old]

theorem permutationOn_run (order : List S) (e : Equiv.Perm S) (ψ : QState S)
    (fixed : ∀ x, x ∉ order → e x = x) :
    Block.run (permutationOn order e) ψ = permUnitary e ψ := by
  induction order generalizing e ψ with
  | nil =>
    have trivialPerm : e = Equiv.refl S := Equiv.ext fun x => fixed x (by simp)
    rw [trivialPerm]
    rfl
  | cons a tail ih =>
    rw [permutationOn]
    split
    · next yes =>
      apply ih
      intro x absent
      by_cases here : x = a
      · exact here.symm ▸ yes
      · exact fixed x (by simp [here,absent])
    · let u := Equiv.swap a (e.symm a)
      have undo : u.trans (u.trans e) = e := by
        ext z
        simp only [u,Equiv.trans_apply,Equiv.swap_apply_self]
      change Block.run (permutationOn tail (u.trans e)) ((Gate.swap a (e.symm a)).run ψ) = _
      rw [swap_run,ih _ _ (fix_tail a tail e fixed),permUnitary_comp,undo]

end

variable [Fintype S]

noncomputable def permutation (e : Equiv.Perm S) : List (Gate S) := by
  classical
  exact permutationOn Finset.univ.toList e

theorem permutation_run (e : Equiv.Perm S) (ψ : QState S) :
    Block.run (permutation e) ψ = permUnitary e ψ := by
  classical
  exact permutationOn_run (Finset.univ : Finset S).toList e ψ (by simp)

theorem permutation_length (e : Equiv.Perm S) :
    (permutation e).length ≤ Fintype.card S := by
  classical
  simpa only [permutation,Finset.length_toList,Finset.card_univ] using
    permutationOn_length (Finset.univ : Finset S).toList e

end Cryptix.CertiAkita.Direct.Control
