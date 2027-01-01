import CryptixProofs.CertiAkita.DirectControlSupportGates

/-!
# Counting possible output labels on a metered tape

Each ordinary oracle call is a basis permutation for the fixed
table. The propagated cover starts at the specified initial label.
The count of addressed mixes excludes calls, phases and swaps.
-/

namespace Cryptix.CertiAkita.Direct.Control.Support

open Cryptix.CertiFRI.Qrom (QState stdOraclePerm)
open Meter (Circuit Step Gate)

variable {S X Y W : Type}

noncomputable def occupied [Fintype S] (ψ : QState S) : Finset S := by
  classical
  exact Finset.univ.filter fun i => ψ i ≠ 0

theorem occupied_iff [Fintype S] (ψ : QState S) (i : S) :
    i ∈ occupied ψ ↔ ψ i ≠ 0 := by simp [occupied]

theorem Covers.card [Fintype S] {s : Finset S} {ψ : QState S} (h : Covers s ψ) :
    (occupied ψ).card ≤ s.card := by
  classical
  apply Finset.card_le_card
  intro i live
  by_contra miss
  exact (occupied_iff _ _).mp live (h i miss)

def stepMixes : Step X Y W → ℕ
  | .gate g => gateMixes g
  | .call => 0

def mixes : List (Step X Y W) → ℕ
  | [] => 0
  | g :: gs => stepMixes g + mixes gs

theorem mixes_calls_le (gs : List (Step X Y W)) : mixes gs + Step.calls gs ≤ gs.length := by
  induction gs with
  | nil => simp [mixes,Step.calls]
  | cons g gs ih =>
    unfold Step.calls at *
    cases g with
    | gate u =>
      cases u <;> simp only [mixes,stepMixes,gateMixes,List.countP_cons,List.length_cons,
        Bool.false_eq_true,ite_false] <;> omega
    | call =>
      simp only [mixes,stepMixes,List.countP_cons,List.length_cons,ite_true]
      omega

theorem mixes_le (gs : List (Step X Y W)) : mixes gs ≤ gs.length :=
  (Nat.le_add_right _ _).trans (mixes_calls_le gs)

section Cover

variable [DecidableEq X] [DecidableEq Y] [DecidableEq W]
variable (op : Y → Equiv.Perm Y) (H : X → Y)

def stepCover : Step X Y W → Finset (X × Y × W) → Finset (X × Y × W)
  | .gate g,s => gateCover g s
  | .call,s => s.map (stdOraclePerm op H).toEmbedding

theorem step_card (g : Step X Y W) (s : Finset (X × Y × W)) :
    (stepCover op H g s).card ≤ s.card + stepMixes g := by
  cases g with
  | gate u => exact gate_card u s
  | call => simp only [stepCover,Finset.card_map,stepMixes,Nat.add_zero,le_refl]

theorem Covers.step {s : Finset (X × Y × W)} {ψ : QState (X × Y × W)}
    (h : Covers s ψ) (g : Step X Y W) :
    Covers (stepCover op H g s) (Step.run op H g ψ) := by
  cases g with
  | gate u => exact h.gate u
  | call => exact h.permute _

def propagate : List (Step X Y W) → Finset (X × Y × W) → Finset (X × Y × W)
  | [],s => s
  | g :: gs,s => propagate gs (stepCover op H g s)

theorem propagate_card (gs : List (Step X Y W)) (s : Finset (X × Y × W)) :
    (propagate op H gs s).card ≤ s.card + mixes gs := by
  induction gs generalizing s with
  | nil => exact le_rfl
  | cons g gs ih =>
    rw [propagate,mixes,← Nat.add_assoc]
    exact (ih _).trans (Nat.add_le_add_right (step_card op H g s) _)

theorem Covers.exec {s : Finset (X × Y × W)} {ψ : QState (X × Y × W)}
    (h : Covers s ψ) (gs : List (Step X Y W)) :
    Covers (propagate op H gs s) (Step.exec op H gs ψ) := by
  induction gs generalizing s ψ with
  | nil => exact h
  | cons g gs ih => exact ih (h.step op H g)

def reachable (C : Circuit X Y W) := propagate op H C.tape {C.initial}

theorem circuit_cover (C : Circuit X Y W) :
    Covers (reachable op H C) (Step.exec op H C.tape C.init) := by
  have h : Covers {C.initial} C.init := by
    intro i miss
    rw [Circuit.init,ite_eq_right (fun eq => miss (Finset.mem_singleton.mpr eq))]
  exact h.exec op H C.tape

theorem reachable_card (C : Circuit X Y W) :
    (reachable op H C).card ≤ 1 + mixes C.tape := by
  simpa only [reachable,Finset.card_singleton] using propagate_card op H C.tape {C.initial}

end Cover

theorem occupied_cover [Fintype S] (ψ : QState S) : Covers (occupied ψ) ψ := by
  intro i absent
  exact not_not.mp (mt (occupied_iff ψ i).mpr absent)

theorem gate_bound [Fintype S] (g : Gate S) (ψ : QState S) :
    (occupied (g.run ψ)).card ≤ (occupied ψ).card + gateMixes g := by
  classical
  exact ((occupied_cover ψ).gate g).card.trans (gate_card g _)

theorem gate_preserves [Fintype S] (g : Gate S) (ψ : QState S)
    (noMix : gateMixes g = 0) :
    (occupied (g.run ψ)).card = (occupied ψ).card := by
  have forward := gate_bound g ψ
  have reverse := gate_bound g.inverse (g.run ψ)
  have same : gateMixes g.inverse = gateMixes g := by cases g <;> rfl
  rw [g.reversible,same,noMix,Nat.add_zero] at reverse
  rw [noMix,Nat.add_zero] at forward
  exact Nat.le_antisymm forward reverse

theorem permutation_preserves [Fintype S] (e : Equiv.Perm S) (ψ : QState S) :
    (occupied (Cryptix.CertiFRI.Qrom.permUnitary e ψ)).card = (occupied ψ).card := by
  have forward := ((occupied_cover ψ).permute e).card
  have reverse := ((occupied_cover (Cryptix.CertiFRI.Qrom.permUnitary e ψ)).permute e.symm).card
  have cancel : Cryptix.CertiFRI.Qrom.permUnitary e.symm
      (Cryptix.CertiFRI.Qrom.permUnitary e ψ) = ψ := by
    funext i
    simp only [Cryptix.CertiFRI.Qrom.permUnitary,Equiv.symm_symm,Equiv.symm_apply_apply]
  rw [Finset.card_map] at forward
  rw [cancel,Finset.card_map] at reverse
  exact Nat.le_antisymm forward reverse

theorem oracle_preserves [Fintype X] [Fintype Y] [Fintype W]
    (op : Y → Equiv.Perm Y) (H : X → Y) (ψ : QState (X × Y × W)) :
    (occupied (Step.run op H .call ψ)).card = (occupied ψ).card :=
  permutation_preserves (stdOraclePerm op H) ψ

theorem circuit_bound [Fintype X] [Fintype Y] [Fintype W] (C : Circuit X Y W)
    (op : Y → Equiv.Perm Y) (H : X → Y) :
    (occupied (Step.exec op H C.tape C.init)).card ≤ 1 + mixes C.tape := by
  classical
  exact (circuit_cover op H C).card.trans (reachable_card op H C)

theorem circuit_length [Fintype X] [Fintype Y] [Fintype W] (C : Circuit X Y W)
    (op : Y → Equiv.Perm Y) (H : X → Y) :
    (occupied (Step.exec op H C.tape C.init)).card + C.calls ≤ 1 + C.tape.length := by
  have counts := mixes_calls_le C.tape
  rw [Circuit.tape_calls] at counts
  have used := circuit_bound C op H
  omega

end Cryptix.CertiAkita.Direct.Control.Support
