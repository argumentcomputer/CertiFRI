import CryptixProofs.CertiAkita.DirectControlGatesSwap

/-!
# Compiling controlled blocks into the existing addressed gates

The layout equivalence identifies the control and target registers.
The compiler changes only the basis addresses of a swap, a Hadamard
pair or a phase. A block placed on one control value leaves all other
amplitudes unchanged. Consequently the disjoint blocks can be run in
any order that visits each control exactly once.
-/

namespace Cryptix.CertiAkita.Direct.Control

open Meter
open Cryptix.CertiFRI.Qrom (QState permUnitary permUnitary_comp)

variable {S I T : Type} (e : S ≃ I × T)

def gateAt (i : I) : Gate T → Gate S
  | .swap a b => .swap (e.symm (i,a)) (e.symm (i,b))
  | .mix a b ne => .mix (e.symm (i,a)) (e.symm (i,b))
      (fun same => ne (congrArg Prod.snd (e.symm.injective same)))
  | .phase a d => .phase (e.symm (i,a)) d

theorem gateAt_run (i : I) (g : Gate T) (ψ : QState S) (t : T) :
    (gateAt e i g).run ψ (e.symm (i,t)) =
      g.run (fun z => ψ (e.symm (i,z))) t := by
  cases g <;> simp [gateAt,Gate.run,Gate.hadamard,permUnitary,Equiv.symm_swap,Equiv.swap_apply_def]
  all_goals split_ifs <;> first | rfl | simp_all

theorem gateAt_off {i j : I} (ne : j ≠ i) (g : Gate T) (ψ : QState S) (t : T) :
    (gateAt e i g).run ψ (e.symm (j,t)) = ψ (e.symm (j,t)) := by
  cases g <;> simp [gateAt,Gate.run,Gate.hadamard,permUnitary,Equiv.symm_swap,
    Equiv.swap_apply_def,ne]

private theorem step_run {V : Type} (g : Gate V) (tail : List (Gate V)) (ψ : QState V) :
    Block.run (g :: tail) ψ = Block.run tail (g.run ψ) := rfl

theorem blockAt_run (i : I) (gs : List (Gate T)) (ψ : QState S) (t : T) :
    Block.run (gs.map (gateAt e i)) ψ (e.symm (i,t)) =
      Block.run gs (fun z => ψ (e.symm (i,z))) t := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g tail ih =>
    rw [List.map_cons,step_run,step_run,ih]
    exact congrArg (fun φ => Block.run tail φ t) (funext (gateAt_run e i g ψ))

theorem blockAt_off {i j : I} (ne : j ≠ i) (gs : List (Gate T)) (ψ : QState S) (t : T) :
    Block.run (gs.map (gateAt e i)) ψ (e.symm (j,t)) = ψ (e.symm (j,t)) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g tail ih =>
    rw [List.map_cons,step_run,ih,gateAt_off e ne]

variable (g : I → List (Gate T))

def slicesOn (order : List I) := order.flatMap fun i => (g i).map (gateAt e i)

theorem slicesOn_length (order : List I) :
    (slicesOn e g order).length = (order.map (fun i => (g i).length)).sum := by
  simp only [slicesOn,List.length_flatMap,List.length_map]

theorem slicesOn_off (order : List I) (ψ : QState S) (i : I) (t : T) (absent : i ∉ order) :
    Block.run (slicesOn e g order) ψ (e.symm (i,t)) = ψ (e.symm (i,t)) := by
  induction order generalizing ψ with
  | nil => rfl
  | cons j tail ih =>
    obtain ⟨ne,skip⟩ := not_or.mp (mt List.mem_cons.mpr absent)
    rw [slicesOn,List.flatMap_cons,Block.append]
    exact (ih _ skip).trans (blockAt_off e ne (g j) ψ t)

theorem slicesOn_run (order : List I) (ψ : QState S) (i : I) (t : T)
    (once : order.Nodup) (present : i ∈ order) :
    Block.run (slicesOn e g order) ψ (e.symm (i,t)) =
      Block.run (g i) (fun z => ψ (e.symm (i,z))) t := by
  induction order generalizing ψ with
  | nil => cases present
  | cons j tail ih =>
    obtain ⟨missing,unique⟩ := List.nodup_cons.mp once
    rw [slicesOn,List.flatMap_cons,Block.append]
    rcases List.mem_cons.mp present with rfl|live
    · exact (slicesOn_off e g tail _ _ _ missing).trans (blockAt_run e _ _ _ _)
    · have ne : i ≠ j := fun same => missing (same ▸ live)
      exact (ih _ unique live).trans (congrArg (fun φ => Block.run (g i) φ t)
        (funext (blockAt_off e ne (g j) ψ)))

variable [Fintype I]

noncomputable def slices : List (Gate S) := slicesOn e g Finset.univ.toList

theorem slices_run (ψ : QState S) (i : I) (t : T) :
    Block.run (slices e g) ψ (e.symm (i,t)) =
      Block.run (g i) (fun z => ψ (e.symm (i,z))) t :=
  slicesOn_run e g _ ψ i t (Finset.nodup_toList _) (by simp)

theorem slices_length : (slices e g).length = ∑ i, (g i).length := by
  classical
  rw [slices,slicesOn_length,← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp

end Cryptix.CertiAkita.Direct.Control
