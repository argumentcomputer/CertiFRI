import CryptixProofs.CertiAkita.LinkMaskOverlay

/-!
# Conditioning a measured event on the complementary oracle

The event may inspect the whole ambient function. A controlled input
embedding sends addresses in the image to the active register and
the others to a second register indexed by the ambient type. The
latter register is available even when the complement is empty.
Conditioning retains exactly Q active calls.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Restriction

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X D W : Type}

def splice (e : X ↪ D) (F : X → Digest64) (G : Extra e → Digest64) : D → Digest64 :=
  Sum.elim F G ∘ (partition e).symm

theorem splice_on (e : X ↪ D) (F : X → Digest64) (G : Extra e → Digest64) (x : X) :
    splice e F G (e x) = F x := by
  simp only [splice,Function.comp_apply,recover,Sum.elim_inl]

theorem splice_extra (e : X ↪ D) (F : X → Digest64) (G : Extra e → Digest64)
    (z : Extra e) : splice e F G (partition e (.inr z)) = G z := by
  simp only [splice,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]

theorem splice_off (e : X ↪ D) (F : X → Digest64) (G : Extra e → Digest64)
    (d : D) (outside : d ∉ Set.range e) : splice e F G d = G ⟨d,outside⟩ :=
  splice_extra e F G ⟨d,outside⟩

private def route (e : X ↪ D) (d : D) : X ⊕ D :=
  match (partition e).symm d with
  | .inl x => .inl x
  | .inr _ => .inr d

private theorem unroute (e : X ↪ D) : Function.LeftInverse (Sum.elim e id) (route e) := by
  intro d
  obtain ⟨x|z,rfl⟩ := (partition e).surjective d
  · simp only [route,Equiv.symm_apply_apply,Sum.elim_inl]
    exact (active e x).symm
  · simp only [route,Equiv.symm_apply_apply,Sum.elim_inr,id_eq]

private def address (e : X ↪ D) : D ↪ X ⊕ D :=
  ⟨route e,(unroute e).injective⟩

private theorem join_eq (e : X ↪ D) (F : X → Digest64) (G : D → Digest64) :
    Sum.elim F G ∘ address e = splice e F (fun z => G (partition e (.inr z))) := by
  funext d
  obtain ⟨x|z,rfl⟩ := (partition e).surjective d <;>
    simp only [splice,Function.comp_apply,address,Function.Embedding.coeFn_mk,route,
      Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

variable [Fintype X] [Fintype D] [DecidableEq X] [DecidableEq D] [Fintype W]

theorem ambient_bound (e : X ↪ D) (A : Prover D Digest64 W) (Q : ℕ)
    (P : W → (D → Digest64) → Prop) (B : ℝ) (x₀ : X)
    (fixed : ∀ (G : Extra e → Digest64) (U : Type) [Fintype U]
      (C : Prover X Digest64 U) (read : U → W),
      probability C xor Q (fun u F => P (read u) (splice e F G)) ≤ B) :
    probability A xor Q P ≤ B := by
  let D' := InputEmbed.simulator (address e) A
  let S := JointSingle.simulator D' x₀ (e x₀)
  let event := fun (u : JointSingle.Work X D Digest64 W)
      (F : X → Digest64) (G : D → Digest64) => P u.2.2 (Sum.elim F G ∘ address e)
  have first := InputEmbed.probability_eq (address e) A xor Q P
  have second := JointSingle.probability_eq D' xor x₀ (e x₀) Q
    (fun w H => P w (H ∘ address e))
  have bound : S.probability₂ xor Q event ≤ B := by
    apply Joint.left_bound
    intro G
    simp only [event,join_eq]
    exact fixed (fun z => G (partition e (.inr z))) _ (S.left xor G) (fun u => u.2.2.2.2)
  exact first.trans_le (second.trans_le bound)

end Cryptix.CertiAkita.Qrom.Restriction
