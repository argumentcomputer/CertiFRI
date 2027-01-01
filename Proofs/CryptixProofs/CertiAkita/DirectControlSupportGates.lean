import CryptixProofs.CertiAkita.MeterCircuit

/-!
# Propagating a finite support bound through addressed gates

The covering set is computed from the labels alone, without testing
any complex amplitude for equality to zero. A swap permutes the cover,
a phase leaves it unchanged, and a two-label mix adds at most one
label. When neither input is occupied, the mix adds no label.
-/

namespace Cryptix.CertiAkita.Direct.Control.Support

open Cryptix.CertiFRI.Qrom (QState permUnitary)
open Meter (Gate)

variable {S : Type}

def Covers (s : Finset S) (ψ : QState S) := ∀ i, i ∉ s → ψ i = 0

theorem Covers.permute {s : Finset S} {ψ : QState S} (h : Covers s ψ) (e : Equiv.Perm S) :
    Covers (s.map e.toEmbedding) (permUnitary e ψ) := by
  intro i miss
  apply h
  intro present
  exact miss (Finset.mem_map.mpr ⟨e.symm i,present,e.apply_symm_apply i⟩)

def gateMixes : Gate S → ℕ
  | .mix _ _ _ => 1
  | _ => 0

variable [DecidableEq S]

def spread (a b : S) (s : Finset S) :=
  if a ∈ s then insert b s else if b ∈ s then insert a s else s

theorem spread_card (a b : S) (s : Finset S) : (spread a b s).card ≤ s.card+1 := by
  unfold spread
  split
  · exact Finset.card_insert_le _ _
  · split
    · exact Finset.card_insert_le _ _
    · exact Nat.le_succ _

theorem spread_keeps (a b : S) (s : Finset S) : s ⊆ spread a b s := by
  unfold spread
  split
  · exact Finset.subset_insert _ _
  · split
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _

theorem spread_pair (a b : S) {s : Finset S} (live : a ∈ s ∨ b ∈ s) :
    a ∈ spread a b s ∧ b ∈ spread a b s := by
  by_cases ha : a ∈ s
  · simp only [spread,ite_eq_left ha]
    exact ⟨Finset.mem_insert_of_mem ha,Finset.mem_insert_self _ _⟩
  · have hb := live.resolve_left ha
    simp only [spread,ite_eq_right ha,ite_eq_left hb]
    exact ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hb⟩

def gateCover : Gate S → Finset S → Finset S
  | .swap a b,s => s.map (Equiv.swap a b).toEmbedding
  | .mix a b _,s => spread a b s
  | .phase _ _,s => s

theorem gate_card (g : Gate S) (s : Finset S) :
    (gateCover g s).card ≤ s.card + gateMixes g := by
  cases g with
  | mix a b _ => exact spread_card _ _ _
  | phase => exact le_rfl
  | swap => simp only [gateCover,gateMixes,Finset.card_map,Nat.add_zero,le_refl]

private theorem swap_eq (a b : S) (ψ : QState S) :
    (Gate.swap a b).run ψ = permUnitary (Equiv.swap a b) ψ := by
  funext i
  simp only [Gate.run,permUnitary,Equiv.symm_swap,Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem Covers.gate {s : Finset S} {ψ : QState S} (h : Covers s ψ) (g : Gate S) :
    Covers (gateCover g s) (g.run ψ) := by
  cases g with
  | swap a b =>
    rw [swap_eq]
    exact h.permute _
  | phase a d =>
    intro i away
    have empty := h i away
    simp only [Gate.run,empty,mul_zero,ite_self]
  | mix a b ne =>
    intro i away
    change i ∉ spread a b s at away
    have empty := h i (fun hi => away (spread_keeps a b s hi))
    rw [Gate.run,Gate.hadamard]
    by_cases live : a ∈ s ∨ b ∈ s
    · obtain ⟨ha,hb⟩ := spread_pair a b live
      have na : i ≠ a := fun eq => away (eq.symm ▸ ha)
      have nb : i ≠ b := fun eq => away (eq.symm ▸ hb)
      rw [ite_eq_right na,ite_eq_right nb,empty]
    · obtain ⟨ha,hb⟩ := not_or.mp live
      rw [h a ha,h b hb,empty,add_zero,sub_zero,zero_div,ite_self,ite_self]

end Cryptix.CertiAkita.Direct.Control.Support
