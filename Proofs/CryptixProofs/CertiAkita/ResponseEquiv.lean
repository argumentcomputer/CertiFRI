import CryptixProofs.CertiAkita.MarkedQuery

/-!
# Relabel a finite quantum oracle answer register

A bijection of answer types induces a change of basis on prover states,
a conjugated oracle operation and a bijection of full oracle tables.
The query count and final measured workspace are preserved pointwise.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom.ResponseEquiv

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X U V W : Type} (e : U ≃ V)

/-- Read a relabeled response, apply the old permutation in the old
basis, and relabel its output. -/
def operation (op : U → Equiv.Perm U) (v : V) : Equiv.Perm V :=
  e.symm.trans ((op (e.symm v)).trans e)

theorem operation_blank (op : U → Equiv.Perm U) (u₀ : U)
    (hop : ∀ u, op u u₀ = u) (v : V) : operation e op v (e u₀) = v := by
  simp only [operation, Equiv.trans_apply, Equiv.symm_apply_apply, hop, Equiv.apply_symm_apply]

def layout : (X × U × W) ≃ (X × V × W) :=
  Equiv.prodCongr (Equiv.refl X) (Equiv.prodCongr e (Equiv.refl W))

def embed (ψ : QState (X × U × W)) : QState (X × V × W) :=
  fun s => ψ ((layout e).symm s)

theorem unembed (ψ : QState (X × U × W)) : embed e.symm (embed e ψ) = ψ := by
  funext ⟨x,u,w⟩
  change ψ (x, e.symm (e u), w) = _
  rw [Equiv.symm_apply_apply]

def liftStep (F : QState (X × U × W) → QState (X × U × W))
    (ψ : QState (X × V × W)) : QState (X × V × W) :=
  embed e (F (embed e.symm ψ))

theorem lift_embed (F : QState (X × U × W) → QState (X × U × W))
    (ψ : QState (X × U × W)) : liftStep e F (embed e ψ) = embed e (F ψ) := by
  rw [liftStep, unembed]

theorem call (op : U → Equiv.Perm U) (H : X → U) (ψ : QState (X × U × W)) :
    permUnitary (stdOraclePerm (operation e op) (e ∘ H)) (embed e ψ) =
      embed e (permUnitary (stdOraclePerm op H) ψ) := by
  funext ⟨x,v,w⟩
  change ψ (x, e.symm (e ((op (e.symm (e (H x)))).symm (e.symm v))), w) =
    ψ (x, (op (H x)).symm (e.symm v), w)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable [Fintype X] [Fintype U] [Fintype V] [Fintype W]

theorem embed_norm (ψ : QState (X × U × W)) : sqNorm (embed e ψ) = sqNorm ψ :=
  Equiv.sum_comp (layout e).symm (fun s => ‖ψ s‖ ^ 2)

theorem lift_unitary {F : QState (X × U × W) → QState (X × U × W)}
    (h : IsUnitary F) : IsUnitary (liftStep e F) where
  map_add ψ φ := by
    funext s
    exact congrFun (h.map_add (embed e.symm ψ) (embed e.symm φ)) ((layout e).symm s)
  map_smul c ψ := by
    funext s
    exact congrFun (h.map_smul c (embed e.symm ψ)) ((layout e).symm s)
  preserve_sqNorm ψ := by
    rw [liftStep, embed_norm, h.preserve_sqNorm, embed_norm]

theorem measure_embed (ψ : QState (X × U × W)) (P : W → Prop) :
    measProb (fun v => P v.2.2) (embed e ψ) = measProb (fun v => P v.2.2) ψ := by
  have project : proj (fun v => P v.2.2) (embed e ψ) =
      embed e (proj (fun v => P v.2.2) ψ) := rfl
  rw [measProb, project, embed_norm]
  rfl

variable (A : Prover X U W) (op : U → Equiv.Perm U)

def simulator : Prover X V W where
  init := embed e A.init
  norm := (embed_norm e A.init).trans A.norm
  step j := liftStep e (A.step j)
  unitary j := lift_unitary e (A.unitary j)

theorem run_simulator (H : X → U) (Q : ℕ) :
    runWithOracle (e ∘ H) (simulator e A).step (permOracleV (operation e op))
      (simulator e A).init Q =
    embed e (runWithOracle H A.step (permOracleV op) A.init Q) := by
  induction Q with
  | zero => rfl
  | succ j ih =>
    change permUnitary (stdOraclePerm (operation e op) (e ∘ H))
      (liftStep e (A.step j) (runWithOracle _ _ _ _ j)) = _
    rw [ih, lift_embed, call]
    rfl

theorem readout_eq (H : X → U) (Q : ℕ) (P : W → Prop) :
    measProb (fun v => P v.2.2) ((simulator e A).step Q
      (runWithOracle (e ∘ H) (simulator e A).step (permOracleV (operation e op))
        (simulator e A).init Q)) =
    measProb (fun a => P a.2.2) (A.step Q (runWithOracle H A.step (permOracleV op) A.init Q)) := by
  rw [run_simulator]
  have step : (simulator e A).step Q = liftStep e (A.step Q) := rfl
  rw [step, lift_embed, measure_embed]

variable [DecidableEq X]

/-- Exact equality for arbitrary final events, including events involving
the entire relabeled table and an adaptively chosen output. -/
theorem probability_eq (Q : ℕ) (P : W → (X → V) → Prop) :
    probability A op Q (fun w H => P w (e ∘ H)) =
      probability (simulator e A) (operation e op) Q P := by
  let keys : (X → U) ≃ (X → V) := Equiv.piCongrRight fun _ => e
  unfold probability
  rw [Fintype.card_congr keys]
  congr 1
  symm
  rw [← Equiv.sum_comp keys]
  exact Finset.sum_congr rfl fun H _ => readout_eq e A op H Q (fun w => P w (e ∘ H))

end Cryptix.CertiAkita.Qrom.ResponseEquiv
